module

public import XXZ.BeaconWidth

/-!
# Sandwiching a two-site current by an imaginary-time contraction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Beacon

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}

def flow (L : ℕ) (x : Cell) := Three.flow (0:Site L) (project L x)
def wave (g : Box t K μ) (x : Cell) := flow g.L x *ᵥ g.v
def delayed (g : Box t K μ) (x : Cell) (u : ℝ) := Upper.kernel g.H u *ᵥ wave g x

theorem wave_len (g : Box t K μ) (x : Cell) : len (wave g x) ≤ 2 := by
  have hh (i j : Site g.L) : ‖hop i j‖ ≤ 1 :=
    (Kick.prod (ladder_op_norm i true) (ladder_op_norm j false)).trans_eq (one_mul _)
  have he : ‖flow g.L x‖ ≤ 2 :=
    (norm_sub_le ..).trans ((add_le_add (hh ..) (hh ..)).trans (by norm_num))
  exact (len_mul he (len_unit g.unit).le).trans_eq (mul_one _)

theorem delayed_len (hg : PureField g) (hr : Zone t K) (hu : 0 ≤ u) (x : Cell) :
    len (delayed g x u) ≤ 2 := by
  have he := (hg.flow hr hu).small (wave g x)
  rw [one_pow,one_mul] at he
  exact (Real.sqrt_le_sqrt he).trans (wave_len ..)

theorem delayed_cost (hg : PureField g) (hr : Zone t K) (hu : 0 < u) (x : Cell) :
    (ev (delayed g x u) g.H).re ≤ 4/u := by
  have he : ‖ev (wave g x) (Upper.kernel g.H u*g.H*Upper.kernel g.H u)‖ ≤ 4/u := by
    have hh := ((hg.after hu).mul (hg.flow hr hu.le).small) (wave g x)
    rw [mul_one] at hh
    have h₁ := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ 1/u)] at h₁
    rw [← br_ev]
    apply (Time.bound ..).trans
    apply (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
    have h := wave_len g x
    change len _ * (1/u * len _) ≤ _
    apply le_trans (b:=2*(1/u*2))
    · exact mul_le_mul h (mul_le_mul_of_nonneg_left h (by positivity))
        (mul_nonneg (by positivity) (len_nn _)) (by norm_num)
    exact le_of_eq (by ring)
  rw [delayed,← br_ev,br_adj,(hg.flow hr hu.le).symm.eq,mulVec_mulVec,mulVec_mulVec,br_ev]
  exact (Complex.re_le_norm _).trans he

theorem wave_pair (g : Box t K μ) (x : Cell) (s : ℝ) :
    br (delayed g x s) (wave g x) =
      ev g.v ((flow g.L x)ᴴ * Upper.kernel g.H s * flow g.L x) := by
  rw [delayed,br_adj,(Upper.kernel_symm (show g.H.IsHermitian from g.pos.isHermitian) s).eq,wave,br_adj,
    mulVec_mulVec,mulVec_mulVec,br_ev,mul_assoc]

theorem decay_sq (g : Box t K μ) (x : Cell) (s : ℝ) :
    mass (delayed g x s) = (br (delayed g x (s+s)) (wave g x)).re := by
  have he := congrArg Complex.re (br_self (delayed g x s))
  rw [Complex.ofReal_re,delayed,br_adj,(Upper.kernel_symm (show g.H.IsHermitian from g.pos.isHermitian) s).eq,
    mulVec_mulVec,Upper.kernel_mul (show g.H.IsHermitian from g.pos.isHermitian),br_re_flip] at he
  exact he.symm

end XY.Square.Beacon
