module

public import XXZ.ThreeRay

/-!
# Centering preserves the determinant inequality and gives a quadratic pencil
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Three

open Upper Matrix Finset

variable {X : Type} [Fintype X] {ψ : Wave X} {A B C P : Op X}
  {i j k : X} {a b c : Bool} {q r s t : ℝ}

def shift (ψ : Wave X) (A : Op X) := A - (mean ψ A:ℂ) • 1

theorem fixed_shift (ψ : Wave X) (ha : Fixed A) : Fixed (shift ψ A) :=
  ha.sub (fixed_one.smul (Complex.conj_ofReal _))

theorem shift_zero (h : Upper.Law ψ) (A : Op X) : mean ψ (shift ψ A) = 0 := by
  rw [shift,mean_sub,mean_smul,show mean ψ 1 = 1 by simp [mean,ev_one,h.unit]]
  ring

theorem shifted_ray (h : Upper.Law ψ) (hr : Plain ψ) (hp : Reg P) (hf : Fixed P)
    (hn : mean ψ P = 1) (i j : X) (b c : Bool) :
    mean ψ (P*shift ψ (signed i b)*shift ψ (signed j c)) ≤
      mean ψ (P*shift ψ (signed i b)) * mean ψ (P*shift ψ (signed j c)) := by
  have ha := ray h hr hp hf (hn.trans_ne one_ne_zero) i j b c
  simp only [shift,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,
    mean_sub,mean_smul,hn] at ha ⊢
  linarith only [ha]

theorem regular (ψ : Wave X) (i : X) (b : Bool) (x : ℝ)
    (hx : 1-x*mean ψ (signed i b) ≠ 0) :
    Reg (pulse (shift ψ (signed i b)) x) := by
  let r := 1-x*mean ψ (signed i b)
  have hc : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hh : Upper.Line 1 (pulse (signed i b)) := by simpa using ladder_line i b zero_le_one
  refine ⟨r,_,?_,hh.good ((x/r:ℝ):ℂ) (by simp)⟩
  rw [pulse,pulse,shift,smul_add,smul_smul,Complex.ofReal_div,mul_div_cancel₀ _ hc,
    smul_sub,smul_smul,show (r:ℂ) = 1-(x:ℂ)*mean ψ (signed i b) by simp [r],sub_smul,one_smul]
  abel

theorem pencil (h : Upper.Law ψ) (hr : Plain ψ) (i j k : X) (a b c : Bool) :
    let A := shift ψ (signed i a)
    let B := shift ψ (signed j b)
    let C := shift ψ (signed k c)
    ∀ x : ℝ, mean ψ (B*C) + x*mean ψ (A*B*C) ≤
      (x*mean ψ (A*B)) * (x*mean ψ (A*C)) := by
  intro A B C
  suffices ∀ x : ℝ, 1-x*mean ψ (signed i a) ≠ 0 →
      mean ψ (B*C) + x*mean ψ (A*B*C) ≤
        (x*mean ψ (A*B)) * (x*mean ψ (A*C)) by
    intro x
    have hl : ∀ᶠ y : ℝ in 𝓝[>] x, 1-y*mean ψ (signed i a) ≠ 0 := by
      by_cases hx : 1-x*mean ψ (signed i a) = 0
      · filter_upwards [self_mem_nhdsWithin] with y hy h₀
        have he := sub_eq_zero.mp hx
        have hn : mean ψ (signed i a) ≠ 0 := right_ne_zero_of_mul (he.symm.trans_ne one_ne_zero)
        exact (show x < y from hy).ne (mul_right_cancel₀ hn (he.symm.trans (sub_eq_zero.mp h₀)))
      · exact ((continuous_const.sub (continuous_id.mul continuous_const)).continuousWithinAt
          (x:=x) (s:=Set.Ioi x)).eventually (eventually_ne_nhds hx)
    have ht : Tendsto id (𝓝[>] x) (𝓝 x) := nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto ((ht.mul_const _).const_add _)
      ((ht.mul_const _).mul (ht.mul_const _)) (hl.mono this)
  intro x hx
  have hf : Fixed (pulse A x) :=
    fixed_one.add ((fixed_shift _ (fixed_signed i a)).smul (Complex.conj_ofReal x))
  have hh : mean ψ (pulse A x) = 1 := by
    rw [pulse,mean_add,mean_smul,shift_zero h]
    simp [mean,ev_one,h.unit]
  have hv := shifted_ray h hr (regular ψ i a x hx) hf hh j k b c
  simpa only [pulse,add_mul,Matrix.smul_mul,one_mul,mean_add,mean_smul,
    shift_zero h,zero_add] using hv

end XY.Square.Three
