module

public import XXZ.SourcesVariation

/-!
# Dual energy and the constant-mode identity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Network

open Finset Sources

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι}
  {p : Parameters} {d : Regime U p} {J : Marks d κ} {X Y Z D V W : κ → ℝ}
  {a c s t x y r C : ℝ}

def Bounded (d : Regime U p) (J : Marks d κ) (V : κ → ℝ) (C : ℝ) :=
  ∀ ⦃X : κ → ℝ⦄ (hX : Interior X) (Y : κ → ℝ), reward X Y V ≤ form d J hX Y + C

theorem induced (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (hX : Interior X) (Y : κ → ℝ) :
    Bounded d J (response d J hX Y) (cost d J hX Y) :=
  fun _ hZ D => h.variation J hm hX hZ Y D

theorem Bounded.weaken (h : Bounded d J V C) (hc : C ≤ c) :
    Bounded d J V c := fun _ hX Y => (h hX Y).trans (by gcongr)

theorem Bounded.nonneg (h : Bounded d J V C) : 0 ≤ C := by
  have ht : Tendsto (fun t : ℝ => -(t * ∑ i, (V i)^2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds
      (a:=(0:ℝ)) (s:=Set.Ioi 0))).mul_const (∑ i, (V i)^2)).neg
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa [form,reward,mul_sum] using h (X:=fun _ => t) (fun _ => ht) 0

theorem cost_nonneg (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (hX : Interior X) (Y : κ → ℝ) : 0 ≤ cost d J hX Y :=
  (induced h hm J hX Y).nonneg

theorem cost_shift (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (hX : Interior X) (Y : κ → ℝ) (t : ℝ) :
    cost d J hX (Y + t • X) = cost d J hX Y +
      t * ((∑ i, Y i) - ∑ i, X i * response d J hX Y i) := by
  simp only [cost,form,response,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul,
    h.ward J hm hX,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem column (h : Prepared d) (hm : 0 < magnetization p) (J : Marks d κ)
    (hX : Interior X) (Y : κ → ℝ) :
    ∑ i, X i * response d J hX Y i = ∑ i, Y i := by
  by_contra hn
  let r := (∑ i, Y i) - ∑ i, X i * response d J hX Y i
  have hr : r ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
  have hh := cost_nonneg h hm J hX (Y + ((-1-cost d J hX Y)/r) • X)
  rw [cost_shift h hm,show (∑ i, Y i) - ∑ i, X i * response d J hX Y i = r from rfl,
    div_mul_cancel₀ _ hr] at hh
  linarith

end XY.Square.Network
