module

public import XXZ.DecayStack
public import XXZ.TimeUnique

/-!
# Power-law decay in imaginary time after the thermodynamic limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset Matrix Selection Pulse.Iso

variable {t K μ s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ} {a : Series t K μ ω}
variable {P : Time.TableFlow}

theorem value (hq : PureField q) (hr : Zone t K) (hs : 0 ≤ s) :
    ‖temporalW (Time.pair q) s‖ = field q (hot q s) 0 := by
  have he : temporalW (Time.pair q) s =
      ev q.v (W (0 : Site q.L) * Upper.kernel q.H s * W 0) := by
    rw [W_expand]
    simp [temporalW,Time.pair,Upper.Generating.channel]
  have hf := hq.flow hr hs
  have hp := Upper.corrY_nonneg (hq.law hr) q.real hf 0 0
  rw [he,field,project_zero,hot_value,Upper.W_corr q.real hf.real,Complex.norm_real,
    Real.norm_of_nonneg hp,Complex.ofReal_re]

theorem time_tend (ha : ∀ i, PureField (a.p i)) (hr : Zone t K)
    (hf : Euclidean t K μ ω P) (hs : 0 ≤ s) :
    Tendsto (fun i => field (a.p i) (hot (a.p i) s) 0) atTop (𝓝 ‖temporalW P s‖) := by
  obtain ⟨Q,hq,hp⟩ := Time.orbit ha hr
  have hl (b c : Bool) :
      Tendsto (fun i => Time.pair (a.p i) [(0,b)] s [(0,c)]) atTop
        (𝓝 (P [(0,b)] s [(0,c)])) := by
    rw [Time.euclidean_unique hf hq _ hs]
    exact hp _ _ _ hs
  exact (((((hl false true).add (hl true false)).sub (hl false false)).sub (hl true true)).norm).congr
    fun i => value (ha i) hr hs

theorem square_tend (a : Series t K μ ω) (L : ℕ) :
    Tendsto (fun i => XY.sample L (k (a.p i).state)) atTop (𝓝 (XY.sample L (k ω))) := by
  simp only [Gram.sample_eq,Gram.cross]
  exact (tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => k_tend a _).div_const _

theorem temporal (hr : Zone t K) (hk : 0 ≤ K) (hw : Minimizes t K (2*K) ω)
    (hm : transverse ω = M t K (2*K)) (hf : Euclidean t K (2*K) ω P) (L : ℕ) (s : ℝ)
    (hs : (L+3:ℝ)^3 ≤ s) :
    Real.sqrt (L+3:ℝ) * ‖temporalW P s‖ ≤ 5 + 2*loss t := by
  obtain ⟨a,ha,he⟩ := even_series hr.pos hr.bound hw hm
  have hz := time_tend ha hr hf ((by positivity : 0 ≤ (L+3:ℝ)^3).trans hs)
  have hl := le_of_tendsto_of_tendsto (hz.const_mul (2 * Real.sqrt (L+3:ℝ)))
    ((((square_tend a L).const_mul (4 * (L+3:ℝ))).const_add 1).add_const (4*loss t))
    (Eventually.of_forall fun i => finite_time (ha i) hr hk (he i) hs)
  linarith only [hl,square_decay hr hk hw hm L]

end XY.Square.Decay
