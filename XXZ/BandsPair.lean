module

public import XXZ.BandsMode
public import XXZ.NetworkMirror
public import XXZ.BoardMean

/-!
# Translation and point symmetries of energy-weighted two-spin correlations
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

def Regular (f : ℝ → ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] {H : Op X} (h : H.IsHermitian) {e : Equiv.Perm X},
    MovesOp e H H → MovesOp e (atOp h f) (atOp h f)

theorem power (n : ℕ) : Regular (fun x => x^n) := by
  intro X _ H h e he
  rw [atOp_power]
  exact he.pow n

theorem pole (hu : 0 < u) : Regular (Lines.kernel u) := by
  intro X _ H h e he
  have hv : atOp h (Lines.kernel u) = filterOp H u := (resolve_filter h hu).symm
  rw [hv,filterOp]
  exact he.mul (move_inverse ((he.pow _).add (.smul _ (.one e))))

def two (hg : Ground t K (2*K) L ψ) (q : Bool) (f : ℝ → ℝ) (i j : Site L) :=
  (ev ψ (axis q i * atOp hg.positive.isHermitian f * axis q j)).re

def coeff (hg : Ground t K (2*K) L ψ) (q : Bool) (f : ℝ → ℝ) (x : Cell) :=
  two hg q f 0 (project L x)

theorem shift_sym {e : Equiv.Perm (Site L)} (he : Network.Sym e) :
    MovesOp e (liftCost t K ψ) (liftCost t K ψ) := (he _ _ _).sub (.smul _ (.one _))

theorem moved {e : Equiv.Perm (Site L)} (he : Network.Sym e) (hv : move e ψ = ψ)
    (hg : Ground t K (2*K) L ψ) (hr : Regular f) (q : Bool) (i j : Site L)
    (hc : color L (e i) * color L (e j) = color L i * color L j) :
    two hg q f (e i) (e j) = two hg q f i j := by
  have hu : MovesOp e (atOp hg.positive.isHermitian f) (atOp hg.positive.isHermitian f) :=
    hr _ (shift_sym he)
  have hx (x : Site L) : MovesOp e (spinX x) (spinX (e x)) := by
    have hl (a : Bool) : MovesOp e (ladder x a) (ladder (e x) a) := by
      simpa using MovesOp.word e [(x,a)]
    exact .smul _ ((hl _).add (hl _))
  have hz (x : Site L) : MovesOp e (spinZ x) (spinZ (e x)) :=
    (.sub (.edge _ _ _) (.smul _ (.one _)))
  cases q
  · have hi := (((hx i).mul hu).mul (hx j)).expectation ψ
    rw [hv] at hi
    exact congrArg Complex.re hi
  · have hi := (((hz i).mul hu).mul (hz j)).expectation ψ
    rw [hv] at hi
    simp only [two,axis,ite_true,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      ← Complex.ofReal_mul,ev_smul,hi]
    rw [mul_comm (color L (e j)),hc,mul_comm (color L i)]

theorem displaced (hl : Even (L+3)) (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hr : Regular f) (q : Bool) (i j : Site L) :
    two hg q f i (i+j) = two hg q f 0 j := by
  have he := moved (Network.shift_sym i) (hg.invariant ht i) hg hr q 0 j (by
    simp only [Equiv.coe_addLeft,color_add hl]
    rw [mul_mul_mul_comm,color_unit,one_mul])
  simpa only [Equiv.coe_addLeft,add_zero] using he

theorem swapped (hg : Ground t K (2*K) L ψ) (q : Bool) (f) (i j : Site L) :
    two hg q f i j = two hg q f j i := by
  have h := ev_adjoint ψ (axis q i * atOp hg.positive.isHermitian f * axis q j)
  rw [conjTranspose_mul,conjTranspose_mul,adj,adj,atOp_adj,← Matrix.mul_assoc] at h
  rw [two,two,h,Complex.conj_re]

end XY.Square.Bands
