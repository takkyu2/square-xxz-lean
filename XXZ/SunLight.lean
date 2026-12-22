module

public import XXZ.SunWork

/-!
# Discarding very crowded meshes at fixed volume and temperature
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sun

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

theorem lightly [NeZero n] [NeZero B] (hw : Gale.law t K (Disk.dt N*β) L N Z)
    (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β) (hs : 0 ≤ s)
    (hp : Sleet.Fits p n B) (hh : Tempo β N n)
    (hg : (Disk.dt N*β)*(budget t K β L + s*(β*volume L)) ≤ c) :
    Rare (Crown.weight (L:=L) (n:=N) t K (Disk.dt N*β)) Z s (fun _ : p.Blocks => fun u => ¬light (Disk.dt N*β) c u) := by
  intro S
  by_cases he : S = ∅
  · subst S
    simpa [event] using
      (show ∑ u : Story L N, Crown.weight t K (Disk.dt N*β) u ≤ Z from hw)
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
  have hd := Frost.dtpos hb N
  have hn : (S.card:ℝ) ≤ β*volume L :=
    le_trans (Nat.cast_le.mpr (card_le_univ S)) (Region.size_cost hp hh)
  have hx (u : Story L N) := (Crown.weight_pos ht hk hd u).le
  have hu (u : Story L N) (hu : ¬light (Disk.dt N*β) c u) :
      budget t K β L + s*(β*volume L) ≤ (work u:ℝ) :=
    le_of_mul_le_mul_left (hg.trans (not_le.mp hu).le) hd
  refine ((work_moment hw ht hk hb).tail hx _
    (fun u h => hu u (h i hi))).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) (hw.nn ht hk hd))
  linarith [mul_le_mul_of_nonneg_left hn hs]

theorem mesh_small (hc : 0 < c) (β a : ℝ) : ∀ᶠ N in atTop, Disk.dt N*β*a ≤ c := by
  have hh := (Disk.dt_pos.mono_right nhdsWithin_le_nhds).mul_const β |>.mul_const a
  rw [zero_mul,zero_mul] at hh
  exact hh.eventually (ge_mem_nhds hc)

end XY.Square.Sun
