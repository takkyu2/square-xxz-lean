module

public import XXZ.DotsFactors

/-!
# A lower-triangular checker for a factored spin block
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots

open Finset Matrix Pulse.Axis Pulse.Iso

variable {L : ℕ} {i j : Site L} {g t : ℝ} {ψ : Wave (Site L)}
  {w : World} {f : Cell → Cell}

def Mode.width : Mode → ℕ
  | .half _ => 2
  | .skew => 4
  | .both _ _ => 8

def inspect (d : Names) (R : Library) (m : Mode) (H : Index) (a b : Column) (i : ℕ) :=
  mulR (scalar a.weights b.weights) (projectRow d R H m a b i)

def stripe (d : Names) (R : Library) (m : Mode) (H : Index) (a : Column) :
    List Column → ℕ → Report
  | [], _ => blank
  | b::l, i => sumR (inspect d R m H a b i) (stripe d R m H a l (Nat.add i m.width))

def rowReport (d : Names) (R : Library) (m : Mode) (H : Index) (a : Column) (l : List Column) :=
  sumR (inspect d R m H a a 0) (mulR 2 (stripe d R m H a l m.width))

abbrev Data := List (Column × Index)

def matrix (d : Names) (R : Library) (m : Mode) : Data → Report
  | [] => blank
  | (a,H)::l => sumR (rowReport d R m H a (l.map Prod.fst)) (matrix d R m l)

def block (d : Names) (R : Library) (m : Mode) (l : Data) :=
  testR (l.all (fun a => a.1.audit m)) (matrix d R m l)

variable {m : Mode} {a b : Column} {l : List Column}

theorem inspect_ok (d : Names) (R H i) (ha : Ready m a) (hb : Ready m b) :
    Comes d.D (inspect d R m H a b i) (fun w => weight m w Column.weights a b) :=
  (projected d R H i ha hb).mul _

theorem stripe_ok (d : Names) (R H i) (ha : Ready m a) (hl : ∀ b ∈ l, Ready m b) :
    Comes d.D (stripe d R m H a l i) (fun w => total l (weight m w Column.weights a)) := by
  induction l generalizing i with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons b l ih =>
    exact (inspect_ok d R H i ha (hl b List.mem_cons_self)).add
      (ih (Nat.add i m.width) fun c hc => hl c (List.mem_cons_of_mem _ hc))

theorem rectangle_cons (w) (ha : Ready m a) (hl : ∀ b ∈ l, Ready m b) :
    rectangle m w Column.weights (a::l) =
      weight m w Column.weights a a + ((2:ℤ):ℝ) * total l (weight m w Column.weights a)
        + rectangle m w Column.weights l := by
  simp only [rectangle,total_cons,total_add]
  rw [show total l (fun b => weight m w Column.weights b a) =
    total l (weight m w Column.weights a) from total_eq fun b hb => weight_sym _ _ (hl b hb) ha]
  push_cast
  ring

theorem matrix_ok (d : Names) (R) {u : Data} (h : ∀ a ∈ u.map Prod.fst, Ready m a) :
    Comes d.D (matrix d R m u) (fun w => rectangle m w Column.weights (u.map Prod.fst)) := by
  induction u with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons a u ih =>
    simp only [List.map_cons,List.forall_mem_cons] at h
    have hh := ((inspect_ok d R a.2 0 h.1 h.1).add
      ((stripe_ok d R a.2 m.width h.1 h.2).mul 2)).add (ih h.2)
    filter_upwards [hh] with w hw
    rw [List.map_cons,rectangle_cons w h.1 h.2]
    exact hw

def Positive (D : Index) (a : Report) : Prop :=
  a.ok = true → ∀ᶠ w in large, w.Iso → ∃ z : ℝ, Means (value D w) a z ∧ 0 ≤ z

theorem block_ok (d : Names) (R m l) : Positive d.D (block d R m l) := by
  intro h
  have ha := (Bool.and_eq_true_iff.mp h).1
  have hl : ∀ a ∈ l.map Prod.fst, Ready m a := by
    intro a hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    exact ready (List.all_eq_true.mp ha b hb)
  filter_upwards [matrix_ok d R hl,factors_pos hl] with w hw h' _
  exact ⟨_,Means.test fun _ => hw,h'⟩

theorem Positive.add {D : Index} {a b : Report} (ha : Positive D a) (hb : Positive D b) :
    Positive D (sumR a b) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  filter_upwards [ha h₁,hb h₂] with w hw h' hi
  obtain ⟨u,hu,h₁⟩ := hw hi
  obtain ⟨v,hv,h₂⟩ := h' hi
  exact ⟨_,hu.add hv,add_nonneg h₁ h₂⟩

theorem Positive.multiple {D : Index} {a : Report} (ha : Positive D a) (n : ℕ) :
    Positive D (mulR n a) := by
  intro h
  filter_upwards [ha h] with w hw hi
  obtain ⟨u,hu,h₁⟩ := hw hi
  exact ⟨_,hu.mul n,mul_nonneg (by positivity) h₁⟩

end XY.Square.Dots
