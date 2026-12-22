module

public import XXZ.BootEnergy

/-!
# The heat probe in the real skew convention
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bootstrap

open Finset Matrix Selection Pulse.Iso Three
open scoped ComplexOrder

variable {t K μ h E s r u v C D δ A : ℝ} {L n m N j : ℕ} {ψ : Wave (Site L)}
  {S T U V : Finset (Site L)} {x y : Tile.Point} {q : Box t K μ}

def value (q : Box t K μ) (u : ℝ) :=
  (ev q.v (W (0:Site q.L) * Upper.kernel q.H u * W 0)).re

def probe (q : Box t K μ) (u : ℝ) := (-Complex.I) • Decay.hot q u

theorem move (q : Box t K μ) (u : ℝ) :
    (br (probe q u) (Upper.skew 0 *ᵥ q.v)).re = value q u := by
  rw [value,← Decay.hot_value,probe,smul_br,W,← Upper.skew_eq,Matrix.smul_mulVec,br_smul]
  simp

theorem energy (hq : PureField q) (hr : Zone t K) (hu : 0 < u) :
    (ev (probe q u) q.H).re ≤ 1/u := by
  rw [probe,ev_scale,norm_neg,Complex.norm_I,one_pow,one_smul]
  exact Decay.hot_energy hq hr hu

theorem squares (hq : PureField q) (hr : Zone t K) (hu : 0 ≤ u) :
    mass (Decay.hot q u) = value q (u+u) := by
  have ht := hq.flow hr hu
  have hh : q.H.IsHermitian := q.pos.isHermitian
  rw [← Complex.ofReal_re (mass _),← br_self,Decay.hot,br_adj,ht.symm.eq,mulVec_mulVec,
    Upper.kernel_mul hh,br_re_flip]
  exact Decay.hot_value q _

theorem value_bounds (hq : PureField q) (hr : Zone t K) (hu : 0 ≤ u) :
    0 ≤ value q u ∧ value q u ≤ 1 := by
  rw [← show u/2 + u/2 = u by ring,← squares hq hr (by positivity : 0 ≤ u/2)]
  exact ⟨mass_nonneg _,Decay.hot_bound hq hr (by positivity)⟩

theorem value_mono (hq : PureField q) (hr : Zone t K) (hu : 0 ≤ u) (hv : u ≤ v) :
    value q v ≤ value q u := by
  have he : Decay.hot q (v/2) =
      Upper.kernel q.H ((v-u)/2) *ᵥ Decay.hot q (u/2) := by
    rw [Decay.hot,Decay.hot,mulVec_mulVec,Upper.kernel_mul (show q.H.IsHermitian from q.pos.isHermitian),
      show (v-u)/2 + u/2 = v/2 by ring]
  have hh := (hq.flow hr (by linarith : 0 ≤ (v-u)/2)).small (Decay.hot q (u/2))
  rw [← he,one_pow,one_mul,squares hq hr (by linarith : 0 ≤ v/2),squares hq hr (by positivity),
    add_halves,add_halves] at hh
  exact hh

theorem probe_bound (hq : PureField q) (hr : Zone t K) (hu : 0 ≤ u) :
    mass (probe q u) ≤ value q u := by
  rw [probe,mass_smul,norm_neg,Complex.norm_I,one_pow,one_mul,squares hq hr hu]
  exact value_mono hq hr hu (by linarith)

theorem value_eq (hq : PureField q) (hr : Zone t K) (hu : 0 ≤ u) :
    ‖temporalW (Time.pair q) u‖ = value q u := by
  rw [Decay.value hq hr hu,Decay.field,project_zero,Decay.hot_value,value]

theorem heat_tail (hq : PureField q) (hr : Zone t K) (hu : 0 < u) :
    q.h * value q u ≤ 1/u := by
  have hv : 0 < u/2 := by positivity
  have he : br q.v (Decay.hot q (u/2)) = 0 := by
    rw [Decay.hot,Decay.source,mulVec_mulVec,br_ev,(hq.flow hr hv.le).left,
      W,← Upper.skew_eq,ev_smul,Upper.skew_ev q.real,mul_zero]
  have hh := Decay.hot_energy hq hr hv
  have hb := squares hq hr hv.le
  rw [add_halves] at hb
  obtain ⟨E,ha,hg⟩ := hq
  have hl := hg.gap hr.pos.le hr.bound q.field (Decay.hot q (u/2))
  rw [he,norm_zero,zero_pow (by decide : 2≠0),sub_zero,hb,← ha] at hl
  rw [div_div_eq_mul_div,one_mul] at hh
  rw [div_eq_mul_inv (2:ℝ)] at hh
  rw [div_eq_mul_inv]
  linarith only [hl,hh]

end XY.Square.Bootstrap
