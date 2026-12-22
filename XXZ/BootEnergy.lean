module

public import XXZ.BootWindow
public import XXZ.SourceGap

/-!
# Energy and final-scale variance of a normalized transverse window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bootstrap

open Finset Matrix Selection Pulse.Iso Three

variable {t K μ h E s r u v C D δ A : ℝ} {L n m N j : ℕ} {ψ : Wave (Site L)}
  {S T U V : Finset (Site L)} {x y : Tile.Point} {q : Box t K μ}

def trial (ψ : Wave (Site L)) (S : Finset (Site L)) := Three.mode S *ᵥ ψ

theorem trial_cost (hg : FieldGround t K μ h E L ψ) (hh : |h| ≤ 1) (S : Finset (Site L)) :
    (ev (trial ψ S) (gapOp t K μ h E L)).re ≤ 16 * Near.magnitude t K μ / S.card := by
  let a := (S.card:ℝ)⁻¹
  let u (i) := if i ∈ S then a else 0
  have hu : ∑ i, (u i)^2 = a := by
    simp only [u,ite_pow,zero_pow (by decide : 2≠0),← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul]
    unfold a
    by_cases he : (S.card:ℝ) = 0
    · rw [he]; norm_num
    field_simp
  have ht : Instrument.mode W u = Complex.I • Three.mode S := by
    simp only [Instrument.mode,u,apply_ite (Complex.ofReal),Complex.ofReal_zero,ite_smul,
      zero_smul,← sum_filter,filter_mem_eq_inter,univ_inter,Three.mode,Three.box,W,← Upper.skew_eq,
      ← Finset.smul_sum]
    exact smul_comm ..
  have he := Near.bill hg hh u
  rw [ht,hu,Matrix.smul_mulVec,ev_scale,Complex.norm_I,one_pow,one_smul] at he
  exact he.trans_eq (div_eq_mul_inv _ _).symm

theorem orthogonal (hr : Upper.Plain ψ) (S : Finset (Site L)) :
    br ψ (trial ψ S) = 0 := by
  rw [trial,br_ev,Three.mode,Three.box,ev_smul,ev_sum]
  simp [Upper.skew_ev hr]

theorem trial_final (hg : FieldGround t K μ h E L ψ) (hr : Zone t K)
    (hh : 0 < h) (hh' : h ≤ 1) (hp : Upper.Plain ψ) (S : Finset (Site L)) :
    2*h * mass (trial ψ S) ≤ 16 * Near.magnitude t K μ / S.card := by
  have hh₁ := hg.gap hr.pos.le hr.bound hh (trial ψ S)
  rw [orthogonal hp,norm_zero,zero_pow (by decide : 2≠0),sub_zero] at hh₁
  exact hh₁.trans (trial_cost hg (by rwa [abs_of_pos hh]) S)

theorem align (q : Box t K μ) : Three.Aligned q.v (amplitude q.state).re := by
  intro i
  have hh := Dynamic.uniform_amp (uniform_table q.uniform) i
  change pureMoments q.v [(i,false)] = amplitude q.state at hh
  rw [← hh]
  simp [Three.mean,pureMoments]

end XY.Square.Bootstrap
