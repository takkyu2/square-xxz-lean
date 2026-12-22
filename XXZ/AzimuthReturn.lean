module

public import XXZ.AzimuthDirection

/-!
# Recovering a direction from its skew part and the radial errors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Azimuth

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud
open Weave
open Strand

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}
variable {S₀ : Op X → Prop} {M : ℕ}

theorem return_id (A B : Op X) :
    (1+Aᴴ*B)*(1-Aᴴ*B) = errorTerm A + Aᴴ*A*errorTerm B +
      Aᴴ * adOp A (Bᴴ*B) + Aᴴ * adOp Bᴴ B * A - Aᴴ*B*flux A B := by
  unfold errorTerm adOp flux
  noncomm_ring

theorem return_le (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hv : mass v = 1)
    (h₁ : len (errorTerm A *ᵥ v) ≤ r) (h₂ : len (errorTerm B *ᵥ v) ≤ r)
    (h₃ : ‖adOp A (Bᴴ*B)‖ ≤ r) (h₄ : ‖adOp Bᴴ B‖ ≤ r)
    (h₅ : len (flux A B *ᵥ v) ≤ r) :
    len ((1+Aᴴ*B) *ᵥ ((1-Aᴴ*B) *ᵥ v)) ≤ 5*r := by
  have h₆ := ((len_op (adOp A (Bᴴ*B)) v).trans_eq
    (by rw [len_unit hv,mul_one] : _ = ‖adOp A (Bᴴ*B)‖)).trans h₃
  have h₇ := (len_mul h₄ ((len_contract ha v).trans_eq (len_unit hv))).trans_eq (mul_one _)
  rw [mulVec_mulVec,return_id,sub_mulVec,add_mulVec,add_mulVec,add_mulVec]
  simp only [← mulVec_mulVec]
  have h₂' := (len_contract (adj_le ha) _).trans ((len_contract ha _).trans h₂)
  have h₅' := (len_contract (adj_le ha) _).trans ((len_contract hb _).trans h₅)
  exact (len_sub ..).trans ((add_le_add ((len_add ..).trans (add_le_add
    ((len_add ..).trans (add_le_add ((len_add ..).trans (add_le_add h₁ h₂'))
      ((len_contract (adj_le ha) _).trans h₆))) ((len_contract (adj_le ha) _).trans h₇)))
    h₅').trans_eq (by ring))

theorem normed_mass (hv : 0 < len v) : 0 < mass v := by
  rw [← len_sq]; positivity

theorem discarded (ha : ‖A‖ ≤ 1) (hv : mass v = 1) (hr : 0 < r)
    (hm : down n ≤ r^16) (hu : r ≤ 1) (hs : r ≤ a)
    (hc : let w := errorTerm (unit A n) *ᵥ v
          r^4 < len w → a ≤ mass (A *ᵥ rescale w)) :
    len (errorTerm (unit A n) *ᵥ v) ≤ r^4 := by
  by_contra! hh
  have he := hc hh
  have hw := normed_mass ((pow_pos hr 4).trans hh)
  rw [rescale,mulVec_smul,mass_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt hw.le,le_inv_mul_iff₀ hw,← len_sq] at he
  have ht := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hh (by positivity) (by decide : (2:ℕ) ≠ 0)) hr
  have hx := (he.trans (removed ha hv n)).trans hm
  have hy : r^16 ≤ (r^4)^2*r := by
    rw [← pow_mul,← pow_succ]; exact pow_le_pow_of_le_one hr.le hu (by decide)
  exact (not_lt_of_ge (hx.trans hy)) (ht.trans_le (mul_le_mul_of_nonneg_left hs (sq_nonneg _)))

theorem alignment (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (hv : mass v = 1)
    (hr : 0 < r) (hu : r ≤ 1) (hs : 4*r ≤ a)
    (hc : let w := (1-(unit A n)ᴴ*unit B m) *ᵥ v
          r^4 < len w → Close A B (rescale w) a)
    (hd : len ((1+(unit A n)ᴴ*unit B m) *ᵥ ((1-(unit A n)ᴴ*unit B m) *ᵥ v)) ≤ 5*r^4) :
    len ((unit A n-unit B m) *ᵥ v) ≤ 2*r := by
  have ht := minus_dir (unit_le ha n) (unit_le hb m) hv
  apply le_of_sq_le_sq _ (by positivity)
  suffices len ((1-(unit A n)ᴴ*unit B m) *ᵥ v) ≤ r^2 by linarith only [ht,this,sq_nonneg r]
  by_contra! hw
  have h₀ := (pow_pos hr 2).trans hw
  have h₁ := pow_le_pow_of_le_one hr.le hu (by decide : 2 ≤ (4:ℕ))
  have he := (hc (h₁.trans_lt hw)).same ha hb (rescale_ok (normed_mass h₀)) n m
  rw [rescale,mulVec_smul,len_scale,Complex.norm_real,Real.norm_eq_abs,
    ← len,abs_of_pos (inv_pos.mpr h₀),← mul_assoc,mul_right_comm,le_mul_inv_iff₀ h₀] at he
  have hh := mul_lt_mul_of_pos_left hw (pow_pos (lt_of_lt_of_le (by positivity) hs) 2)
  have hx := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) (sq_nonneg r)
  linarith only [he,hh,hx,hd,pow_pos hr 4]

end XY.Square.Azimuth
