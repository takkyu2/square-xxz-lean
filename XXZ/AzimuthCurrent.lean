module

public import XXZ.AzimuthSample

/-!
# Averaging the light-current estimate over two possibly overlapping windows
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

omit [Nonempty J] [Nonempty Y] in
theorem mean_current (f : J → Site L) (g : Y → Site L) :
    flux (Cloud.sample f false) (Cloud.sample g false) =
      (↑(pop J)⁻¹:ℂ) • ((↑(pop Y)⁻¹:ℂ) •
        ∑ i, ∑ j, SwapTail.current (f i) (g j)) := by
  rw [flux,sample_adj,sample_adj]
  simp only [Cloud.sample,collective,Matrix.smul_mul,Matrix.mul_smul,SwapTail.current,hop,
    Bool.not_false,sum_sub_distrib]
  rw [smul_comm (↑(pop Y)⁻¹:ℂ),Finset.sum_mul,Finset.mul_sum,smul_sub,smul_sub]
  simp only [Finset.sum_mul,Finset.mul_sum]

theorem mean_small (F : J → ℂ) (h : ∀ i, ‖F i‖ ≤ b) :
    ‖(↑(pop J)⁻¹:ℂ) * ∑ i, F i‖ ≤ b := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pop_pos _)),
    inv_mul_le_iff₀ (pop_pos _)]
  exact (norm_sum_le ..).trans ((sum_le_sum fun i _ => h i).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul]; rfl))

theorem mean_test (f : J → Site L) (g : Y → Site L)
    (h : ∀ i j, ‖br u (SwapTail.current (f i) (g j) *ᵥ ψ)‖ ≤ b) :
    ‖br u (flux (Cloud.sample f false) (Cloud.sample g false) *ᵥ ψ)‖ ≤ b := by
  rw [mean_current,smul_mulVec,smul_mulVec,br_smul,br_smul]
  simp only [Matrix.sum_mulVec,br_sum]
  rw [mul_sum]
  exact mean_small _ fun i => mean_small _ (h i)

theorem Piece.flux (hA : S₀ A) (hB : S₀ B) (hs : ∀ B, S₀ B → S₀ Bᴴ)
    (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : Piece S₀ 2 (Azimuth.flux A B) := by
  have hu : ‖A‖ ≤ 2 := ha.trans (by norm_num)
  have hw : ‖B‖ ≤ 2 := hb.trans (by norm_num)
  exact (Piece.prod (adj_le hu) hw (.atom (hs _ hA)) (.atom hB)).minus
    (.prod (adj_le hw) hu (.atom (hs _ hB)) (.atom hA))

theorem flux_test (d : System S₀ H C δ) (ha : S₀ A) (hb : S₀ B)
    (hl : ‖A‖ ≤ 1) (hr : ‖B‖ ≤ 1) (hv : Strand.Base H v)
    (hc : 2^12*δ*C ≤ s) (ht : ∀ w, mass w ≤ 1 → (ev w H).re ≤ s →
      ‖br w (flux A B *ᵥ v)‖ ≤ b) :
    len (flux A B *ᵥ v)^2 ≤ 2*b := by
  have he := d.cost hv (Piece.flux ha hb d.adj hl hr)
  change _ ≤ 2^12*δ*C at he
  have hm := matrix_le hv.unit.le (flux_le hl hr)
  have hp := hv.lower (flux A B *ᵥ v)
  have h₁ : ‖((1/2:ℝ):ℂ)‖ = 1/2 := by rw [Complex.norm_real,Real.norm_eq_abs]; norm_num
  have hx := ht (((1/2:ℝ):ℂ) • (flux A B *ᵥ v)) (by rw [mass_smul,h₁]; linarith)
    (by rw [ev_scale,Complex.smul_re,smul_eq_mul,h₁]; linarith only [he,hp,hc])
  rw [smul_br,norm_mul,Complex.norm_conj,h₁,br_self,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mass_nonneg _)] at hx
  rw [len_sq]; linarith

end XY.Square.Azimuth
