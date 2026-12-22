module

public import XXZ.MirrorField

/-!
# A positive matrix representative across each bond cut
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mirror

open Finset Matrix

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ} {t K h E s : ℝ} {z : ℂ}
  {ψ φ : Wave (Site L)}


theorem ray {μ : ℝ} (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L ψ) (hf : FieldGround t K μ h E L φ) (A : Op (Site L)) :
    ev ψ A = ev φ A := by
  obtain ⟨i,_,hi⟩ := hg.gap_mode ht hk hh.le
  have hn : ‖br φ ψ‖ = 1 := by
    rw [hf.overlap hh hi,← hg.overlap hh hi,br_self,hg.unit]
    simp
  have hd : conj (br φ ψ) * br φ ψ = 1 := by rw [Complex.conj_mul',hn]; norm_num
  have he : ψ = br φ ψ • φ := by
    have hu : br (ψ - br φ ψ • φ) (ψ - br φ ψ • φ) = 0 := by
      rw [sub_br,smul_br,br_sub,br_sub,br_smul,br_smul,br_flip ψ φ,br_self,br_self,hg.unit,hf.unit]
      simp [mul_comm (br φ ψ) _,hd]
    rw [br_self,Complex.ofReal_eq_zero] at hu
    apply sub_eq_zero.mp
    funext σ
    exact by_contra fun hne => (mass_pos_at hne).ne' hu
  calc
    ev ψ A = ev (br φ ψ • φ) A := congrArg (fun v => ev v A) he
    _ = ev φ A := by rw [← br_ev,mulVec_smul,smul_br,br_smul,← mul_assoc,hd,one_mul,br_ev]

theorem first_ground (hp : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : FieldGround t K (2*K) h E L ψ) (a : Bool) (u : Site L) :
    FieldGround t K (2*K) h E L ((line hp a u).first ψ) := by
  let d := line hp a u
  have h₁ := (d.first_mass ψ).trans hg.unit
  have h₂ := (d.second_mass ψ).trans hg.unit
  have hn := hg.lower (d.second ψ)
  have hm := hg.lower (d.first ψ)
  have hz := congrArg Complex.re hg.ev_zero
  rw [gap_reward _ _ _ _ hg.unit,Complex.zero_re] at hz
  rw [gap_reward _ _ _ _ h₁] at hm
  rw [gap_reward _ _ _ _ h₂] at hn
  refine ⟨h₁,?_,hg.lower⟩
  have hb := (change_total (z := 1) (by simp) hp ht hk a u ψ hg.unit).2
  have hs := reward_ref hp h a u ψ
  change total _ (d.first ψ) + total _ (d.second ψ) ≤ _ at hb
  change reward h (d.first ψ) + reward h (d.second ψ) = _ at hs
  have hps := ev_real_le_posSemidef (gap_hermitian ..) hg.lower
  rw [← quadratic_kernel hps,gap_reward _ _ _ _ h₁]
  linarith

end XY.Square.Mirror
