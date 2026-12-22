module

public import XXZ.CanalRealize

/-!
# A uniform moment estimate for finite families of measurements
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Canal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable (ho : 2 ∣ L+3)

theorem test (ht : 0 < t) (hk : 2*t < K) (hb : 0 < β)
    (D : I → Gate L) (b : I → ℝ) (hs : ∀ i, Stable (D i).toFrame t K (b i)) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (j : Fin N → I) (E : Story L N → Prop)
      (r : Story L N → ℝ),
      (∀ u, E u → Realized ho (D ∘ j) (Disk.dt N * β) u (r u)) →
      Limit (Crown.weight t K (Disk.dt N * β)) (Crown.moment t K 0 β L) E
        (fun u => r u - (volume L + outlay (D ∘ j) (Disk.dt N * β) (b ∘ j) + 1)) := by
  filter_upwards [eventually_all.mpr fun i => growth _ (hs i) hb (inv_pos.mpr hb)] with N hn
  intro _ j E r hr
  apply Ridge.shift.mpr
  have hg : GoodNorm (D ∘ j) t K (Disk.dt N * β) (fun i => b (j i) + β⁻¹) :=
    fun i => by simpa only [Function.comp_apply,add_assoc] using hn (j i)
  have h := trace _ (dtpos hb N) _ hg
  have hcost : outlay (D ∘ j) (Disk.dt N * β) (fun i => b (j i) + β⁻¹) =
      outlay (D ∘ j) (Disk.dt N * β) (b ∘ j) + 1 := by
    simp only [outlay,mul_add,Function.comp_apply,add_right_comm
      (_ * b _) (_ * β⁻¹) _,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,← mul_assoc (N:ℝ) (Disk.dt N * β),time_total,mul_inv_cancel₀ hb.ne']
  rw [time_total,hcost,← add_assoc] at h
  apply le_trans _ h
  refine sum_le_sum fun u _ => ?_
  split
  · exact read ho _ ht hk (dtpos hb N) (hr u ‹_›)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => filmValue_nn _ ht hk (dtpos hb N) ..

end XY.Square.Canal
