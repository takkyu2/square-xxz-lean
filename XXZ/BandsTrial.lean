module

public import XXZ.BandsValue

/-!
# Inverse energy from Gaussian domination with arbitrary weight at zero
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}

def inverseAt (b : ℝ) (x : ℝ) := if x = 0 then b else x⁻¹

theorem inverse_scalar (x b : ℝ) :
    2*inverseAt (b/2) x - inverseAt (b/2) x*x*inverseAt (b/2) x = inverseAt b x := by
  by_cases hx : x = 0
  · simp [inverseAt,hx]; ring
  simp only [inverseAt,ite_eq_right hx,inv_mul_cancel₀ hx,one_mul]
  ring

theorem inverse_identity (w : Law) (b : ℝ) :
    w (inverseAt b) = 2*w (inverseAt (b/2)) -
      w (fun x => inverseAt (b/2) x*x*inverseAt (b/2) x) := by
  rw [show inverseAt b = (2:ℝ) • inverseAt (b/2) -
      (fun x => inverseAt (b/2) x*x*inverseAt (b/2) x) from
    funext fun x => (inverse_scalar x b).symm,map_sub,map_smul,smul_eq_mul]

theorem trial (h : H.IsHermitian) (v : Wave X) (b D : ℝ) :
    let w := (D:ℂ) • (atOp h (inverseAt (b/2)) *ᵥ v)
    2 * (br w ((D:ℂ) • v)).re - (ev w H).re = D^2 * read h v (inverseAt b) := by
  let f := inverseAt (b/2)
  have he (y : Wave X) : (ev ((D:ℂ) • y) H).re = D^2*(ev y H).re := by
    rw [← br_ev,mulVec_smul,smul_br,br_smul,Complex.conj_ofReal,br_ev,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    ring
  have hh : (br (atOp h f *ᵥ v) v).re = read h v f := by rw [br_re_flip,br_ev,read_op]
  change 2*(br ((D:ℂ) • (atOp h f *ᵥ v)) ((D:ℂ) • v)).re - _ = _
  rw [smul_br,br_smul,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,hh,
    he,penalty,inverse_identity _ b]
  dsimp only [f]
  ring

theorem inverse_bound (hl : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : Ground t K (2*K) L ψ) {w : Site L → ℝ} (he : eig w d) (hd : 0 ≤ d)
    (hj : 0 < Momentum.strength q t K d) (b : ℝ) :
    2 * Momentum.strength q t K d *
        read hg.positive.isHermitian (Momentum.sample q w *ᵥ ψ) (inverseAt b) ≤ ∑ x, w x*w x := by
  let D := Momentum.strength q t K d
  let h := hg.positive.isHermitian
  let v := Momentum.sample q w *ᵥ ψ
  have hh := (Momentum.probe hl ht hk hg he hd q).hessian (ψ:=ψ)
    (by rw [ev_shifted,hg.1,mul_one,sub_self])
    (by simp only [IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,sample_adj])
    ((D:ℂ) • (atOp h (inverseAt (b/2)) *ᵥ v))
  rw [smul_mulVec,ev_smul,ev_one,hg.1,Complex.ofReal_one,mul_one,Complex.ofReal_re] at hh
  have hp := trial h v b D
  apply le_of_mul_le_mul_left _ hj
  dsimp only [v,h,D] at hh hp
  linarith only [hh,hp]

end XY.Square.Bands
