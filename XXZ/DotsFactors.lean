module

public import XXZ.DotsImages

/-!
# Arbitrary rectangular integer factors give positive quadratic forms
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

def scalar : List ℤ → List ℤ → ℤ
  | x::l, y::m => Int.add (Int.mul x y) (scalar l m)
  | _, _ => 0

theorem scalar_sym (l m : List ℤ) : scalar l m = scalar m l := by
  induction l generalizing m with
  | nil => cases m <;> rfl
  | cons a l ih =>
    cases m with
    | nil => rfl
    | cons b m =>
      change a*b + scalar l m = b*a + scalar m l
      rw [mul_comm,ih]

def weight (m : Mode) (w : World) (F : Column → List ℤ) (a b : Column) :=
  (scalar (F a) (F b):ℝ) * form m w a.info b.info

theorem weight_sym {m} {a b} (w F) (ha : Ready m a) (hb : Ready m b) :
    weight m w F a b = weight m w F b a := by
  rw [weight,weight,scalar_sym,(proj_law m).swap w ha.ok hb.ok]

def rectangle (m : Mode) (w : World) (F : Column → List ℤ) (l : List Column) :=
  total l fun a => total l fun b => weight m w F a b

variable {m : Mode} {l : List Column}

theorem rectangle_split (m w F l) :
    rectangle m w F l =
      bil (l.map fun a : Column => (a.info,(F a).headD 0))
        (l.map fun a : Column => (a.info,(F a).headD 0)) (form m w) +
      rectangle m w (fun a => (F a).tail) l := by
  simp only [rectangle,bil,total_map,← total_add]
  apply total_eq
  intro a _
  apply total_eq
  intro b _
  simp only [weight]
  cases F a <;> cases F b <;>
    simp only [List.headD_nil,List.headD_cons,List.tail_nil,List.tail_cons,scalar,
      show ∀ i j : ℤ, Int.add i j = i+j from fun _ _ => rfl,
      show ∀ i j : ℤ, Int.mul i j = i*j from fun _ _ => rfl,
      Int.cast_zero,Int.cast_add,Int.cast_mul,zero_mul,mul_zero,add_mul,add_zero]

theorem rectangle_pos (hl : ∀ a ∈ l, Ready m a)
    (F : Column → List ℤ) (n) (hn : ∀ a ∈ l, (F a).length ≤ n) :
    ∀ᶠ w in large, 0 ≤ rectangle m w F l := by
  induction n generalizing F with
  | zero =>
    apply Eventually.of_forall
    intro w
    exact total_nonneg fun a ha => total_nonneg fun b _ => by
      rw [weight,List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hn a ha))]
      cases F b <;> simp [scalar]
  | succ n ih =>
    have ht : ∀ a ∈ l, (F a).tail.length ≤ n := by
      intro a ha
      simp only [List.length_tail]
      specialize hn _ ha
      omega
    have hp := (proj_law m).pos (l.map fun a => (a.info,(F a).headD 0)) (by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact (hl a ha).ok)
    filter_upwards [hp,ih _ ht] with w hw h'
    rw [rectangle_split]
    exact add_nonneg hw h'

open scoped Classical in
theorem factors_pos (hl : ∀ a ∈ l, Ready m a) :
    ∀ᶠ w in large, 0 ≤ rectangle m w Column.weights l := by
  refine rectangle_pos hl _ (l.toFinset.sup fun a => a.weights.length) ?_
  intro a ha
  exact Finset.le_sup (f:=fun a => a.weights.length) (List.mem_toFinset.mpr ha)

end XY.Square.Dots
