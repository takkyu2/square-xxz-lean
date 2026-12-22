module

public import XXZ.ResponseTube

/-!
# The normalized trace on the entire top eigenspace
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Response

open Metric Ray Pin Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x y r s t a c d C D E ε β u : ℝ} {b : Bool} {n k L : ℕ}
  {F G : ℂ → ℂ} {f g : ℝ → ℝ} {ι : Type} {l : Filter ι}
  {X : Type} [Fintype X] {A B T U V : Op X} {φ : Op X →L[ℂ] ℂ}
variable {J : ℂ → Op X} {i j : X}

def levels (ha : A.IsHermitian) (i : Config X) := -ha.eigenvalues i

theorem levels_min (ha : A.IsHermitian) :
    (∀ i, -Pin.peak A ≤ levels ha i) ∧ ∃ i, levels ha i = -Pin.peak A := by
  refine ⟨fun i => neg_le_neg ?_,?_⟩
  · rw [← mode_energy]
    exact (peak_spec ha).1 _ (mode_unit ha _)
  obtain ⟨i,hi⟩ := select_value ha
  refine ⟨i,?_⟩
  rw [levels,Pin.peak,exp_log_norm ha hi ⟨mode ha i,mode_unit ha i,mode_energy ha i⟩]

def share (ha : A.IsHermitian) (i : Config X) :=
  (if levels ha i = -Pin.peak A then (1:ℝ) else 0) /
    (∑ j, if levels ha j = -Pin.peak A then (1:ℝ) else 0)

theorem share_limit (ha : A.IsHermitian) (i : Config X) :
    Tendsto (fun n : ℕ => weight (levels ha) (n:ℝ) i) atTop (𝓝 (share ha i)) :=
  (weight_limit (levels_min ha).1 (levels_min ha).2 i).comp tendsto_natCast_atTop_atTop

theorem share_nn (ha : A.IsHermitian) (i : Config X) : 0 ≤ share ha i :=
  ge_of_tendsto (share_limit ha i) (Eventually.of_forall fun _ => (weight_pos ..).le)

theorem share_total (ha : A.IsHermitian) : ∑ i, share ha i = 1 := by
  apply tendsto_nhds_unique (tendsto_finsetSum univ fun i _ => share_limit ha i)
  simpa only [weight_sum] using (tendsto_const_nhds (f:=atTop (α:=ℕ)) (x:=(1:ℝ)))

theorem share_peak (ha : A.IsHermitian) {i : Config X} (hi : share ha i ≠ 0) :
    (ev (mode ha i) A).re = Pin.peak A := by
  rw [mode_energy]
  by_contra h
  exact hi (by simp [share,levels,h])

def cold (ha : A.IsHermitian) : Op X →ₗ[ℂ] ℂ where
  toFun B := ∑ i, (share ha i:ℂ) * ev (mode ha i) B
  map_add' B T := by simp [ev_add,mul_add,sum_add_distrib]
  map_smul' z B := by
    simp only [ev_smul,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem cold_apply (ha : A.IsHermitian) (B : Op X) :
    cold ha B = ∑ i, (share ha i:ℂ) * ev (mode ha i) B := rfl

theorem cold_adj (ha : A.IsHermitian) (B : Op X) : cold ha Bᴴ = conj (cold ha B) := by
  simp [cold_apply,ev_adjoint]

theorem cold_limit (ha : A.IsHermitian) (B : Op X) :
    Tendsto (Perron.traceRatio A B) atTop (𝓝 (cold ha B)) := by
  rw [cold_apply]
  refine (tendsto_finsetSum univ fun i _ =>
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (share_limit ha i)).mul_const
      (ev (mode ha i) B)).congr ?_
  intro n
  simp only [Function.comp_apply,Perron.traceRatio,exp_power,resolve_exp ha,trace_resolve,
    trace_resolve_one,weight,partition,levels,neg_mul_neg,Complex.ofReal_div,Complex.ofReal_sum,
    div_mul_eq_mul_div,Finset.sum_div]

end XY.Square.Response
