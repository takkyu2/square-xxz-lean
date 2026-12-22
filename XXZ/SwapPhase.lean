module

public import XXZ.SwapDual

/-!
# Phase-independent current estimates at arbitrary longitudinal interaction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {F : Finset (Edge L)} {m k : ℕ} {e d : Perm (Site L)} {x y z : Site L}
  {ψ : Wave (Site L)} {f : Test (Site L)} {p r a b : ℝ}

variable {X : Type} [Fintype X] {v : Wave (Site L)}

theorem phase (ht : 0 ≤ t) (hh : 0 < h) (hg : FieldGround t K μ h E L ψ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • modulus ψ := by
  let σ : Config (Site L) := fun _ => true
  have hp := norm_pos_iff.mpr (Upper.everywhere ht hh hg σ)
  let c := ψ σ / (‖ψ σ‖:ℂ)
  refine ⟨c,by simp [c,hp.ne'],?_⟩
  let v := ψ - c • modulus ψ
  have hz : v σ = 0 := by
    simp only [v,c,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,modulus]
    rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'),sub_self]
  apply sub_eq_zero.mp
  funext τ
  by_contra hn
  obtain ⟨z,hu⟩ := normalize_wave v (mass_pos_at (σ:=τ) hn)
  have hv : FieldGround t K μ h E L (z • v) :=
    ⟨hu,by simp only [v,mulVec_smul,mulVec_sub,hg.zero,(hg.modulus ht hh.le).zero,
      smul_zero,sub_zero],hg.lower⟩
  exact Upper.everywhere ht hh hv σ (by rw [Pi.smul_apply,hz,smul_zero])

theorem align (w : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ |(conj z * w).re| = ‖w‖ := by
  by_cases h : w = 0
  · exact ⟨1,by simp,by simp [h]⟩
  have hp := norm_pos_iff.mpr h
  refine ⟨w / (‖w‖:ℂ),by simp [h],?_⟩
  rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,Complex.conj_mul',sq,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'),Complex.ofReal_re,
    abs_of_pos hp]

theorem ev_unit (v : Wave X) {z : ℂ} (hz : ‖z‖ = 1) (A : Op X) :
    ev (z • v) A = ev v A := by
  rw [← br_ev,mulVec_smul,smul_br,br_smul,← mul_assoc,Complex.conj_mul',hz,Complex.ofReal_one,
    one_pow,one_mul,br_ev]

theorem absolute (ht : 0 < t) (hh : 0 < h) (hg : FieldGround t K μ h E L ψ)
    (hv : mass v ≤ 1) {x y : Site L} (hr : 0 ≤ r)
    (he : Safe ψ a p (fun f => r * action ψ univ f) (turn x y)) :
    ‖br v (current x y *ᵥ ψ)‖ ≤
      2*√(r * (2*(ev v (gapOp t K μ h E L)).re/t)) + 2*√p := by
  obtain ⟨c,hc,hg'⟩ := phase ht.le hh hg
  obtain ⟨z,hz,hz'⟩ := align (br v (current x y *ᵥ modulus ψ))
  rw [hg',mulVec_smul,br_smul,norm_mul,hc,one_mul,← hz',← smul_br]
  have hu : mass (z • v) ≤ 1 := by simpa [mass_smul,hz]
  apply (matrix_element (Upper.everywhere ht.le hh hg) hg.unit hu he).trans
  have hb := action_le ht.le hh hg (z • v)
  rw [ev_unit v hz] at hb
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ((le_div_iff₀' ht).mpr hb) hr)) (by norm_num)) _

end XY.Square.SwapTail
