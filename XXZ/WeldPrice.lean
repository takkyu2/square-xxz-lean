module

public import XXZ.WeldSquare

/-!
# Affine bounds for a seam, with zero-probability rows retained
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Finset Real

variable {X : Type} [AddCommGroup X] {h : ℕ}

variable {a b A B d ℓ P Q t s : ℝ}

def weigh (t P Q : ℝ) := (t * P + Q / t) / 2

theorem denominator (ht : 0 < t) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    √P * √Q ≤ weigh t P Q := by
  rw [weigh,le_div_iff₀ (by norm_num)]
  have he := sq_nonneg (t*√P-√Q)
  rw [sub_sq,mul_pow,sq_sqrt hp,sq_sqrt hq] at he
  field_simp
  linarith

theorem seam_tangent (ha : |A| ≤ a) (hb : |B| ≤ b) (hz : d = 0 → a = 0 ∧ b = 0)
    (hd : 0 ≤ d) (hw : d ≤ ℓ) (hs : 0 < s)
    {R : ℝ} (hr : 0 ≤ R) (hc : (s*A-B/s)^2 ≤ ℓ*R) (r : ℝ) :
    r*(s*A+B/s) - (r^2*ℓ+R)/2 ≤ 2*(a*b/d) := by
  have ha' := (abs_nonneg _).trans ha
  have hb' := (abs_nonneg _).trans hb
  rcases hd.eq_or_lt with he|he
  · obtain ⟨rfl,rfl⟩ := hz he.symm
    rw [abs_nonpos_iff.mp ha,abs_nonpos_iff.mp hb]
    simp only [mul_zero,zero_div,add_zero]
    linarith [mul_nonneg (sq_nonneg r) (hd.trans hw)]
  have hp : A * B ≤ a * b := by
    exact le_trans ((le_abs_self _).trans_eq (abs_mul A B)) (mul_le_mul ha hb (abs_nonneg _) ha')
  have hi : (s*A+B/s)^2 ≤ ℓ*R+4*(a*b) := by
    have e : (s*A+B/s)^2 = (s*A-B/s)^2 + 4*(A*B) := by field_simp; ring
    linarith only [e,hc,hp]
  have ht := he.trans_le hw
  calc
    _ ≤ 2 * (a*b/ℓ) := by
      rw [← mul_div_assoc,le_div_iff₀ ht]
      nlinarith only [hi,sq_nonneg (r*ℓ-(s*A+B/s))]
    _ ≤ _ := by gcongr

theorem single_tangent (ha : |A| ≤ a) (hz : d = 0 → a = 0) (hd : 0 ≤ d) (hw : d ≤ ℓ)
    (r : ℝ) : 2*r*A - r^2*ℓ ≤ a*a/d := by
  have he := seam_tangent ha ha (fun h => ⟨hz h,hz h⟩) hd hw (show 0 < (1:ℝ) by norm_num)
    (le_refl (0:ℝ)) (by simp) (2*r)
  simp only [one_mul,div_one] at he
  linarith

namespace Trial

variable {f : Trial X} {u v : Tape X} {x : X}

theorem entry_zero (hz : f.row h x = 0 ∨ f.row h (x + u h) = 0) :
    f.entry h x u = 0 := by
  refine sum_eq_zero fun y hy => ?_
  split
  next he =>
    subst x
    rcases hz with hz|hz
    · exact False.elim ((f.row_pos h hy).ne' hz)
    by_cases hp : y+u ∈ f.live
    · exact False.elim ((f.row_pos h hp).ne' hz)
    rw [f.dead hp,mul_zero]
  rfl

theorem vanish (hz : √(f.row h x) * √(f.row h (x+u h)) = 0) :
    f.entry h x u = 0 := by
  apply entry_zero
  exact (mul_eq_zero.mp hz).imp (sqrt_eq_zero (f.row_nn _ _)).mp (sqrt_eq_zero (f.row_nn _ _)).mp

theorem cross_nn (f : Trial X) (i) (y) (u v) : 0 ≤ f.cross i y u v :=
  div_nonneg (mul_nonneg (f.entry_nn _ _ _) (f.entry_nn _ _ _))
    (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))

theorem horizontal_price (ht : 0 < t) (ha : |A| ≤ f.entry h x u) (r : ℝ) :
    2*r*A - r^2 * weigh t (f.row h x) (f.row h (x+u h)) ≤ f.cross h x u u :=
  single_tangent ha (fun hz => vanish hz)
    (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (denominator ht (f.row_nn _ _) (f.row_nn _ _)) r

theorem vertical_price (ht : 0 < t) (hs : 0 < s) (he : u h = v h)
    (ha : |A| ≤ f.entry h x u) (hb : |B| ≤ f.entry h x v)
    {R : ℝ} (hr : 0 ≤ R) (hc : (s*A-B/s)^2 ≤ weigh t (f.row h x) (f.row h (x+u h))*R)
    (r : ℝ) : r*(s*A+B/s) - (r^2*weigh t (f.row h x) (f.row h (x+u h))+R)/2 ≤
      2*f.cross h x u v :=
  seam_tangent ha hb (fun hz => ⟨vanish hz,vanish (by rw [← he]; exact hz)⟩)
    (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) (denominator ht (f.row_nn _ _) (f.row_nn _ _))
    hs hr hc r

end Trial

end XY.Square.Weld
