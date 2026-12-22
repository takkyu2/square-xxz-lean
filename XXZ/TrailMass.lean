module

public import XXZ.TrailSum

/-!
# Charge bounds from vanishing on every small piece
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tracks

open Finset Facet

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
  {g : I → J → I} {i j x y : I} {S A B : Finset I} {k m : ℕ}
  {w : X → ℝ} {Z s a c : ℝ}

omit [Fintype J] in
theorem sum_pieces (hg : RouteSym g) (S : Finset I) (f : I → ℝ) :
    ∑ i ∈ S, f i = ∑ A ∈ chunks g S 0, ∑ i ∈ A, f i := by
  conv_lhs => rw [← chunks_cover hg S]
  exact sum_biUnion (separate hg)

omit [Fintype J] in
theorem long_only (hg : RouteSym g) (S : Finset I) (f : I → ℝ)
    (hm : ∀ A, Piece g S A → A.card < m → ∑ i ∈ A, f i = 0) :
    ∑ i ∈ S, f i = ∑ A ∈ chunks g S m, ∑ i ∈ A, f i := by
  rw [sum_pieces hg]
  symm
  refine sum_subset (fun _ h => in_chunks.mpr ⟨(in_chunks.mp h).1,Nat.zero_le _⟩) ?_
  intro A ha hv
  have hp := (in_chunks.mp ha).1
  exact hm A hp (lt_of_not_ge (fun he => hv (in_chunks.mpr ⟨hp,he⟩)))

omit [Fintype J] in
theorem long_mass (hg : RouteSym g) (S : Finset I) (f : I → ℝ)
    (hm : ∀ A, Piece g S A → A.card < m → ∑ i ∈ A, f i = 0)
    (hf : ∀ i, |f i| ≤ a) :
    |∑ i ∈ S, f i| ≤ a * mass (chunks g S m) := by
  rw [long_only hg S f hm,mass,Nat.cast_sum,Finset.mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun A _ => ?_)
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using
    sum_le_sum (s:=A) (fun i _ => hf i)

end XY.Square.Tracks
