module

public import XXZ.TraceApart
public import XXZ.TraceScore
public import XXZ.DotsEquations

/-!
# Sparse bilinear contractions of two physical moment columns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands.Spins

open Finset Matrix Instrument Pulse.Axis Dots Momentum

variable {L n m : ℕ} {t K : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {j k : ℕ} {a b : Report} {x : World → ℝ}

def skip (i j : ℕ) : Bool :=
  Nat.beq (Nat.land (bits i) (bits j)) 0 && !(Nat.beq ((i/8)%2) ((j/8)%2))

theorem skip_eq (hi : Fit (tile k)) (hj : Fit (tile j)) (h : skip k j) :
    ∀ᶠ w in large, full w (tile k) (tile j) = 0 := by
  simp only [skip,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at h
  have he : Dots.odd (tile k) ≠ Dots.odd (tile j) := by
    have hl (n v) : (pixels n v).length = n := by
      induction n generalizing v <;> simp_all only [pixels,List.length_cons,List.length_nil]
    simp only [Dots.odd,tile,hl]
    intro he
    have hu (a b : ℕ) (h : (a%2 == 1) = (b%2 == 1)) : a%2 = b%2 := by
      by_cases ha : a%2 = 1
      · rw [ha,beq_self_eq_true] at h
        have := eq_of_beq h.symm
        omega
      have : b%2 ≠ 1 := fun hb => ha (eq_of_beq (by rwa [hb,beq_self_eq_true] at h))
      omega
    have hh := hu _ _ he
    have hn : (k/8)%2 ≠ (j/8)%2 := by
      intro hq
      have hb := Nat.beq_eq.mpr hq
      rw [h.2] at hb
      contradiction
    omega
  have hr := no_intersection h.1
  filter_upwards [vanish_gram hi hj he hr .x,vanish_gram hi hj he hr .y,
    vanish_gram hi hj he hr .z] with w hx hy hz
  rw [full,hx,hy,hz,add_zero,add_zero]

def Good (l : Terms) := ∀ a ∈ l, Fit (tile a.1)

variable (d : Names) (R : Library) (f : Dots.Index)
variable {l r : Terms}

def inner (i : ℕ) : Terms → ℕ → Report
  | [], _ => blank
  | a::u, n =>
    bif skip i a.1 then inner i u n
    else sumR (mulR a.2 (useRule d R i a.1 (f n))) (inner i u (Nat.succ n))

theorem inner_ok (hi : Fit (tile k)) (hr : Good r) (n : ℕ) :
    Comes d.D (inner d R f k r n) (fun w => Dots.val (fun j => full w (tile k) (tile j)) r) := by
  induction r generalizing n with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons b r ih =>
    have hx := hr _ List.mem_cons_self
    have hu : Good r := fun a ha => hr _ (List.mem_cons_of_mem _ ha)
    simp only [inner,cond_eq_ite]
    split
    · rename_i h
      filter_upwards [skip_eq hi hx h,ih hu n] with w hw h'
      rw [Dots.val,total_cons,hw,mul_zero,zero_add]
      exact h'
    exact ((use_ok _ _ _ _ _).mul _).add (ih hu _)

def outer (r : Terms) : Terms → List ℕ → Report
  | [], _ => blank
  | a::u, v =>
    sumR (mulR a.2 (inner d R f a.1 r (v.headD 0))) (outer r u v.tail)

def paired (w : World) (l r : Terms) :=
  bil l r (fun i j => full w (tile i) (tile j))

theorem outer_ok (hl : Good l) (hr : Good r) (v : List ℕ) :
    Comes d.D (outer d R f r l v) (fun w => paired w l r) := by
  induction l generalizing v with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons a l ih =>
    have hu : Good l := fun b hb => hl _ (List.mem_cons_of_mem _ hb)
    have hh := ((inner_ok d R f (hl a List.mem_cons_self) hr (v.headD 0)).mul a.2).add
      (ih hu v.tail)
    filter_upwards [hh] with w hw
    simp only [outer,paired,bil,Dots.val,total_cons,← total_mul,mul_assoc] at hw ⊢
    exact hw

theorem replace {D : Dots.Index} (ha : Comes D a x) (he : confirms a b) : Comes D b x :=
  confirms_eq he ▸ ha

end XY.Square.Bands.Spins
