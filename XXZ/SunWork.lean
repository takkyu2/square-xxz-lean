module

public import XXZ.SunDodge

/-!
# A mesh-independent exponential moment for the total number of records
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

def budget (t K β : ℝ) (L : ℕ) :=
   2*(Real.exp 1-1) * (β * ∑ m : Record L, Crown.rate t K m)

theorem work_moment (hw : Gale.law t K (Disk.dt N * β) L N Z) (ht : 0 < t)
    (hk : 2*t < K) (hb : 0 < β) :
    Cost (Crown.weight t K (Disk.dt N * β)) Z (budget t K β L)
      (fun u : Story L N => (work u:ℝ)) := by
  let D : MeshSet L N := fun _ => univ
  have hh (u : Story L N) : Crown.hits D u = work u := by
    rw [Gale.count_eq]
    suffices marks D u = univ.filter (fun i => u i ≠ none) by rw [this];rfl
    ext i
    simp only [marks,D,mem_filter,mem_univ,true_and,seen,and_true]
    cases u i <;> simp
  have hf : intensity t K (Disk.dt N*β) D = β * ∑ m : Record L, Crown.rate t K m := by
    simp only [intensity,D,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,
      ← mul_assoc]
    rw [mul_assoc (N:ℝ) (Disk.dt N) β,Frost.time_total]
  simpa only [hf,hh,one_mul,budget] using
    (Gale.random hw ht hk (Frost.dtpos hb N) D (show (0:ℝ) ≤ 1 by norm_num))

end XY.Square.Sun
