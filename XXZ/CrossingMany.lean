module

public import XXZ.CrossingWeights

/-!
# A many-particle exchange bound for arbitrary positive stable amplitudes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crossing

open Upper Matrix Finset Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y} {σ : Config Y}
  {p : ℂ[X]} {n d k : ℕ} {a b c s t r ε : ℝ} {w z : ℂ} {M : ℂ → Op Y}
  {x y : Y} {i j : Bool} {l m : List Y}

theorem quadratic (hv : 0 ≤ u) (hn : 0 < (u σ).re) (ha : 0 < a) (hb : 0 < b)
    (hl : l.length = d) (hm : m.length = d)
    (hc : ∀ x ∈ l, ∀ y ∈ m, ‖((ladder x true * ladder y false) *ᵥ u) σ‖ ≤ t*‖u σ‖) :
    let A := (a:ℂ)^2 • quad true l - ((a:ℂ)*b) • (lin true l * lin false m)
        + (b:ℂ)^2 • quad false m;
    -(((A *ᵥ u) σ)/u σ).re ≤ d*((a*b)*(d*t)) := by
  have hu : ((u σ).re:ℂ) = u σ := Complex.ext rfl (Complex.nonneg_iff.mp (hv σ)).2
  have hh := (Complex.re_le_norm _).trans (two_sum hc)
  have he : ‖u σ‖ = (u σ).re := by
    calc
      _ = ‖((u σ).re:ℂ)‖ := congrArg norm hu.symm
      _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
  rw [hl,hm,he] at hh
  have h₁ := (Complex.nonneg_iff.mp (quad_pos true l _ hv σ)).1
  have h₂ := (Complex.nonneg_iff.mp (quad_pos false m _ hv σ)).1
  dsimp only
  rw [← hu,Complex.div_ofReal_re,← neg_div,div_le_iff₀ hn]
  simp only [add_mulVec,sub_mulVec,smul_mulVec,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Complex.add_re,Complex.sub_re,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  linarith only [mul_nonneg (sq_nonneg a) h₁,mul_nonneg (sq_nonneg b) h₂,
    mul_le_mul_of_nonneg_left hh (mul_pos ha hb).le]

theorem many (hu : Upper.Law u) (hv : 0 ≤ u) (hp : ∀ σ, 0 < (u σ).re)
    (ht : 0 < t) (hl : l.length = d) (hm : m.length = d)
    (hg : ∀ x ∈ l, ∀ y ∈ m, x ≠ y)
    (hc : ∀ x ∈ l, ∀ y ∈ m, ‖((ladder x true * ladder y false) *ᵥ u) σ‖ ≤ t*‖u σ‖) :
    ‖((full true l * full false m) *ᵥ u) σ‖ ≤ (d*t)^d*‖u σ‖ := by
  by_cases hd : d = 0
  · simp [hd,List.length_eq_zero_iff.mp (hl.trans hd),List.length_eq_zero_iff.mp (hm.trans hd),full]
  by_cases he : ((full true l * full false m) *ᵥ u) σ = 0
  · rw [he,norm_zero]; positivity
  have hd' : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  let a := ((lin false m *ᵥ u) σ).re
  let b := ((lin true l *ᵥ u) σ).re
  have hb : 0 < b := first_pos hp hv (by omega) he
  rw [(full_commute hg true false).eq] at he
  have ha : 0 < a := first_pos hp hv (by omega) he
  have hj : Plain u := fun τ => Complex.conj_eq_iff_im.mpr
    (Complex.nonneg_iff.mp (hv τ)).2.symm
  obtain ⟨P,hP⟩ := pair_block l m ha.le hb.le
  have hn : u σ ≠ 0 := by intro he; simpa [he] using hp σ
  obtain ⟨p,hp',hf,hr,h₀,h₁,h₂,hT⟩ := hP.coefficients hu hj hn
  rw [hl,hm] at hp' hT
  rw [balance hv rfl rfl] at h₁
  have h₃ := centered hf (h₀.trans_ne hn) hr hp' h₁
    (show 0 < a*b*(d*t) by positivity) (by rw [h₂,h₀]; exact quadratic hv (hp σ) ha hb hl hm hc)
  rw [hT,h₀,smul_mulVec,Pi.smul_apply,smul_eq_mul,norm_mul,norm_mul,norm_pow,norm_pow,
    norm_neg,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,
    abs_of_pos hb,← mul_pow,mul_pow (a*b),mul_left_comm,mul_comm ‖u σ‖] at h₃
  exact le_of_mul_le_mul_left h₃ (by positivity)

end XY.Square.Crossing
