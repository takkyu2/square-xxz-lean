module

public import XXZ.DecayW
public import XXZ.DelayCost
public import XXZ.Stat
public import XXZ.DiagTrace

/-!
# An energy-one vector from an imaginary-time probe
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Decay

open Finset Matrix Selection Pulse.Iso

variable {t K μ s D : ℝ} {L n m : ℕ} {ω : State} {q : Box t K μ} {a : Series t K μ ω}


def source (q : Box t K μ) := W (0 : Site q.L) *ᵥ q.v

def hot (q : Box t K μ) (s : ℝ) := Upper.kernel q.H s *ᵥ source q

theorem source_unit (q : Box t K μ) : mass (source q) = 1 := by
  rw [source,W,← Upper.skew_eq,smul_mulVec,mass_smul,Upper.skew_mass,q.unit,Complex.norm_I]
  norm_num

theorem hot_bound (hq : PureField q) (hr : Zone t K) (hs : 0 ≤ s) :
    mass (hot q s) ≤ 1 := by
  simpa only [hot,source_unit,one_pow,mul_one] using (hq.flow hr hs).small (source q)

theorem hot_energy (hq : PureField q) (hr : Zone t K) (hs : 0 < s) :
    (ev (hot q s) q.H).re ≤ 1/s := by
  let T := Upper.kernel q.H s
  have hf := hq.flow hr hs.le
  have he := ((hq.after hs).mul hf.small).ev_le (source_unit q)
  rw [mul_one,abs_of_pos (by positivity : 0 < 1/s)] at he
  have hu : ev (hot q s) q.H = ev (source q) (T * q.H * T) := by
    rw [hot,← br_ev,br_adj,hf.symm.eq,mulVec_mulVec,mulVec_mulVec,br_ev]
  rw [hu]
  exact (Complex.re_le_norm _).trans he

theorem scaled (hq : PureField q) (hr : Zone t K) {N : ℝ} (hp : 0 < N)
    (hs : N^3 ≤ s) :
    (ev (((N * Real.sqrt N : ℝ):ℂ) • hot q s) q.H).re ≤ 1 := by
  have hsp : 0 < s := lt_of_lt_of_le (by positivity) hs
  rw [ev_scale,Complex.real_smul,Complex.re_ofReal_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),mul_pow,Real.sq_sqrt hp.le,← pow_succ]
  exact (mul_le_mul_of_nonneg_left (hot_energy hq hr hsp) (by positivity : 0 ≤ N^3)).trans
    (by rw [← mul_div_assoc,mul_one,div_le_iff₀ hsp,one_mul]; exact hs)

theorem hot_value (q : Box t K μ) (s : ℝ) :
    (br (hot q s) (W (0 : Site q.L) *ᵥ q.v)).re =
      (ev q.v (W (0 : Site q.L) * Upper.kernel q.H s * W 0)).re := by
  rw [br_re_flip,hot,source,br_adj,(Ray.W_h _).eq,mulVec_mulVec,mulVec_mulVec,br_ev]

end XY.Square.Decay
