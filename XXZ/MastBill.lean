module

public import XXZ.MastReward

/-!
# Charging each marked point and each defective cell at most once
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {D : Stock M} {A : Finset M.r.Blocks} {b x y : ℝ}
variable {T : Finset (Brook.Loop u)} {i : M.r.Blocks} {l : ℕ}

theorem no_overlap (hf : Dawn.free M.r A) :
    (A : Set M.r.Blocks).PairwiseDisjoint (region M) := by
  intro i hi j hj hn
  exact disjoint_left.mpr fun z hz hz' =>
    hf i hi j hj hn ⟨loc M.r z,(mem_filter.mp hz).2,(mem_filter.mp hz').2⟩

theorem defect_count (hf : Dawn.free M.r A) :
    ∑ i ∈ A, ((spots D u i).card:ℝ) ≤ (D.defects (Dike.around M.r A) u).card := by
  have hd : (A : Set M.r.Blocks).PairwiseDisjoint (spots D u) := by
    intro i hi j hj hn
    exact disjoint_left.mpr fun z hz hz' =>
      hf i hi j hj hn ⟨D.up z,(mem_filter.mp hz).2,(mem_filter.mp hz').2⟩
  rw [← Nat.cast_sum,← card_biUnion hd]
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro x hx
  obtain ⟨i,hi,he⟩ := mem_biUnion.mp hx
  obtain ⟨hh,hc⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨hh,(Dike.around_mem ..).mpr ⟨i,hi,hc.swap⟩⟩

theorem total (h : Raid M A u T) (hf : Dawn.free M.r A) (hp : D.Passage a)
    (ha : 0 ≤ a) :
    a*M.R*A.card ≤ D.earn u T (field M A) +
      a*D.R*(D.defects (Dike.around M.r A) u).card := by
  have he := sum_le_sum (s:=A) fun i hi => value_le h hp ha hi
  rw [sum_const,nsmul_eq_mul,mul_comm (A.card:ℝ),sum_add_distrib,← sum_biUnion (no_overlap hf),
    ← Finset.mul_sum] at he
  exact he.trans (add_le_add (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun z _ _ => D.nn ..)) (mul_le_mul_of_nonneg_left (defect_count hf) (by positivity)))

end XY.Square.Mast
