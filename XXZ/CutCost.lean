module

public import XXZ.CutBalance

/-!
# An area lower bound with two boundary terms and no cost assigned to obstructed edges
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cut

open Finset XY.Square.Tile SwapTail

variable {n j k m L R : ℕ} {o u v x y z i : Point} {P : Point → Prop} {A B S : Leaves}
  {t K μ h E δ C D : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ}

def endpoint (P : Point → Prop) (f : Point → ℝ) (i : Point) :=
  if P i then |f i| else 0

def edge (P : Point → Prop) (f : Point → ℝ) (a : ℝ) (i l : Point) :=
  if P i ∧ P l then |a+f i-f l| else 0

def bill (n : ℕ) (P : Point → Prop) (f : Point → ℝ) (B₀ : ℝ) :=
  (∑ y ∈ range (n+1), ((∑ x ∈ range n, edge P f B₀ (x,y) (x+1,y)) +
    endpoint P f (n,y) + endpoint P f (0,y))) +
    ∑ x ∈ range (n+1), ∑ y ∈ range n, edge P f 0 (x,y) (x,y+1)

theorem endpoint_pos (P : Point → Prop) (f : Point → ℝ) (i : Point) : 0 ≤ endpoint P f i := by
  unfold endpoint; split <;> simp

theorem edge_pos (P : Point → Prop) (f : Point → ℝ) (a : ℝ) (i l : Point) :
    0 ≤ edge P f a i l := by unfold edge; split <;> simp

theorem bill_pos (n : ℕ) (P : Point → Prop) (f : Point → ℝ) (B₀ : ℝ) :
    0 ≤ bill n P f B₀ :=
  add_nonneg (sum_nonneg (fun _ _ => add_nonneg (add_nonneg
    (sum_nonneg (fun _ _ => edge_pos ..)) (endpoint_pos ..)) (endpoint_pos ..)))
    (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => edge_pos ..)))

theorem discount {a b : ℝ} {Q : Prop} [Decidable Q] (ha : |a| ≤ 1) (hh : a ≠ 0 → Q) :
    a*b ≤ if Q then |b| else 0 := by
  split
  · apply (le_abs_self ..).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ha
  · rename_i h
    rw [not_not.mp (mt hh h),zero_mul]

theorem pay (h : OpenCut P j) (he : len j = n+1) (B₀ : ℝ) (f : Point → ℝ) :
    (n:ℝ)*quota j*B₀ ≤ bill n P f B₀ := by
  rw [← balance h he]
  apply add_le_add
  · apply sum_le_sum
    intro y _
    rw [sub_eq_add_neg,← neg_mul]
    refine add_le_add (add_le_add (sum_le_sum ?_) ?_) ?_
    · intro x _
      exact discount (east_le ..) east_good
    · exact discount (east_le ..) (fun hv => (east_good hv).1)
    · exact discount (by rw [abs_neg]; exact east_le ..)
        (fun hv => east_edge (neg_ne_zero.mp hv))
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  rw [edge,zero_add]
  exact discount (north_le ..) north_good

theorem area_cost (h : OpenCut P j) (he : len j = n+1) (hn : 0 < n)
    {B₀ : ℝ} (hb : 1 ≤ B₀) (f : Point → ℝ) :
    (len j:ℝ)^2 ≤ 4*bill n P f B₀ := by
  have h₁ : (len j:ℝ) ≤ 2*n := by exact_mod_cast (show len j ≤ 2*n by omega)
  have h₂ : (len j:ℝ) ≤ 2*quota j := by exact_mod_cast quota_half j
  have h₃ := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (by positivity)
  have h₄ := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ (n:ℝ)*quota j) hb
  linarith only [h₃,h₄,pay h he B₀ f]

end XY.Square.Cut
