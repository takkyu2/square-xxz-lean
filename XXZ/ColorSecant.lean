module

public import XXZ.ColorAffine

/-!
# A secant estimate for the reciprocal term including its isotropic endpoint
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {D : Index} {q : Bool} {c e u v : ℤ} {A : Test} {k : ℕ} {G : Sheet}

variable {S T : Signal} {a b x y : ℝ}

namespace Curves

variable {F : Line} {i j z : ℤ}

theorem reciprocal_bound (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : x+y=1) (h : 0 < x*a+y*b) :
    1/(x*a+y*b) ≤ x/a+y/b := by
  have ht : 0 ≤ x*y*(a-b)^2 := by positivity
  have hw : a*b ≤ (x*b+y*a)*(x*a+y*b) := by
    calc
      a*b = (x+y)^2*(a*b) := by rw [he];ring
      _ ≤ _ := by linarith only [ht]
  field_simp
  linarith only [hw]

theorem abs_bound (a b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x+y=1) :
    |x*a+y*b-1| ≤ x*|a-1|+y*|b-1| := by
  rw [show x*a+y*b-1=x*(a-1)+y*(b-1) by linarith only [he]]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy]

theorem control (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : x+y=1) (hm : K=x*a+y*b) (hk : 0 < K) (hs : admissible S)
    (hp : F.eval K ≤ pressureTest w) :
    x*budget S F a + y*budget S F b + money D w S.cells K ≤ S.value D w K := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at hs
  have e' : (0:ℝ) ≤ S.energy := by exact_mod_cast hs.1.1
  have v' : (0:ℝ) ≤ S.recip := by exact_mod_cast hs.1.2
  have f' : (0:ℝ) ≤ S.fee := by exact_mod_cast hs.2
  have hv := mul_le_mul_of_nonneg_left (reciprocal_bound ha hb hx hy he (hm ▸ hk)) v'
  have hf := mul_le_mul_of_nonneg_left (abs_bound a b hx hy he) f'
  have ep : x*F.eval a+y*F.eval b ≤ pressureTest w := by
    apply le_trans _ hp
    rw [Line.eval,Line.eval,Line.eval,hm]
    linarith only [congrArg (fun z : ℝ => z*F.fixed) he]
  rw [budget,budget,Signal.value]
  rw [← hm] at hf hv
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hf,hv,mul_le_mul_of_nonneg_left ep e',
    congrArg (fun z : ℝ => z*S.offset) he]

structure Endpoints (S : Signal) (F : Line) (i j : ℤ) (u v : ℤ) : Prop where
  signs : admissible S
  left : passes S F i u
  right : passes S F j v

theorem Endpoints.lower (h : Endpoints S F i j u v)
    (ha : 0 < unit i) (hb : 0 < unit j) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : x+y=1) (hm : K=x*unit i+y*unit j) (hk : 0 < K)
    (hp : F.eval K ≤ pressureTest w) :
    x*(u:ℝ) + y*(v:ℝ) + money D w S.cells K ≤ S.value D w K :=
  (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left (passes_ok h.left) hx)
    (mul_le_mul_of_nonneg_left (passes_ok h.right) hy)) _).trans
      (control ha hb hx hy he hm hk h.signs hp)

end Curves

end XY.Square.Dots.Prism
