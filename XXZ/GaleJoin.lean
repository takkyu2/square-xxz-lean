module

public import XXZ.GaleWatch

/-!
# Exact additivity for disjoint observation windows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {D : I → MeshSet L N}

def join (D : I → MeshSet L N) : MeshSet L N :=
  fun i => univ.biUnion fun j => D j i

omit [NeZero N] in
theorem add_intensity (t K δ : ℝ)
    (h : ∀ i, (Set.univ : Set I).PairwiseDisjoint fun j => D j i) :
    intensity t K δ (join D) = ∑ j, intensity t K δ (D j) := by
  simp only [intensity,join]
  rw [sum_comm (f:=fun j i => ∑ m ∈ D j i, δ * rate t K m)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_biUnion (by simpa using h i)]

omit [NeZero N] in
theorem add_hits (u : Story L N)
    (h : ∀ i, (Set.univ : Set I).PairwiseDisjoint fun j => D j i) :
    Crown.hits (join D) u = ∑ j, Crown.hits (D j) u := by
  unfold Crown.hits
  rw [sum_comm (f:=fun j i => accept (D j) i (u i))]
  refine sum_congr rfl fun i _ => ?_
  cases u i with
  | none => simp [accept]
  | some m =>
    simp only [accept]
    by_cases hm : m ∈ join D i
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp hm
      rw [sum_eq_single j,ite_eq_left hm,ite_eq_left hj]
      · intro k _ hk
        exact ite_eq_right fun hx => disjoint_left.mp (h i (Set.mem_univ k)
          (Set.mem_univ j) hk) hx hj
      exact fun hn => (hn (mem_univ _)).elim
    rw [ite_eq_right hm]
    exact (sum_eq_zero fun j _ => ite_eq_right fun hj =>
      hm (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)).symm

end XY.Square.Gale
