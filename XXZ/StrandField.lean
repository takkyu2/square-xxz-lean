module

public import XXZ.StrandExtract

/-!
# Testing the contraction against the full gap with a small uniform source
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Strand

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}

theorem move_field (hg : FieldGround q.1 q.2.1 q.2.2 h E L ψ) (hu : mass u = 1) :
    Faint.cost q u ≤ (ev u (gapOp q.1 q.2.1 q.2.2 h E L)).re +
      2*|h| * ‖XY.transverse (Site L)‖ := by
  have hh (w : Wave (Site L)) (hw : mass w = 1) :
      |h*(ev w (XY.transverse (Site L))).re| ≤ |h| * ‖XY.transverse (Site L)‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((Kick.val_abs ..).trans_eq (by rw [hw,mul_one])) (abs_nonneg _)
  have hi := hg.lower (Pin.vector q L)
  rw [gap_energy,(Pin.ground q L).1,mul_one] at hi
  rw [cost_eq,gap_energy,hu,mul_one,mul_one]
  unfold bottom
  linarith only [hi,(abs_le.mp (hh _ (Pin.ground q L).1)).1,(abs_le.mp (hh u hu)).2]

theorem action_of_small (hg : Base H v) (hs : 0 < s) (ha : ‖A‖ ≤ 4)
    (ht : ∀ w, mass w = 1 → (ev w H).re ≤ s/2 → mass (A *ᵥ w) ≤ r^2/2) :
    Action A H r (32/s) := by
  intro w
  have hc := hg.lower w
  have hm := mass_nonneg w
  by_cases he : (s/2)*mass w ≤ (ev w H).re
  · refine (Pulse.mass_bound ..).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [div_mul_eq_mul_div,le_div_iff₀ hs]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ha 2) hm) hs.le).trans
    linarith only [he]
  have hw : 0 < mass w :=
    pos_of_mul_pos_right (hc.trans_lt (lt_of_not_ge he)) (by positivity : 0 ≤ s/2)
  have hh : (ev (rescale w) H).re ≤ s/2 := by
    rw [rescale,ev_scale,Complex.smul_re,smul_eq_mul,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,inv_pow,Real.sq_sqrt hw.le,inv_mul_le_iff₀ hw,mul_comm]
    exact le_of_not_ge he
  have he' := ht _ (rescale_ok hw) hh
  rw [rescale,mulVec_smul,mass_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt hw.le,inv_mul_le_iff₀ hw,mul_comm] at he'
  exact he'.trans (le_add_of_nonneg_right (by positivity))

theorem on_axes (hp : Panel p q L R s ε) (hf : Sampled q R s f₁) (hg : Sampled q R s f₂)
    (ht : FieldGround q.1 q.2.1 q.2.2 h E L ψ) (he : 2400*ε ≤ r^2)
    (hh : 4*|h| * ‖XY.transverse (Site L)‖ ≤ s^16) {z : ℂ} (hz : ‖z‖ = 1) :
    Action (axis (Cloud.defect (Cloud.level p) (Cloud.sample f₁ false) (Cloud.sample f₂ false)) z)
      (gapOp q.1 q.2.1 q.2.2 h E L) r (32/s^16) := by
  have hb : Base (gapOp q.1 q.2.1 q.2.2 h E L) ψ :=
    ⟨ht.unit,gap_hermitian ..,ht.zero,ht.lower⟩
  let A := Cloud.defect (Cloud.level p) (Cloud.sample f₁ false) (Cloud.sample f₂ false)
  have ha : ‖A‖ ≤ 2 := (defect_pack (Cloud.level_nn p) (Cloud.level_le p) f₁ f₂).le
  refine action_of_small hb (pow_pos hp.pos _) ?_ ?_
  · apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Complex.norm_conj,hz,one_mul,one_mul]
    exact (add_le_add ha (adj_le ha)).trans (by norm_num)
  intro w hw hx
  have hc : Faint.cost q w ≤ s^16 := by linarith only [move_field ht hw,hx,hh]
  have h₁ := hp.step hf hg w hw hc
  have h₂ := hp.step hg hf w hw hc
  rw [axis,add_mulVec]
  apply (mass_add_le ..).trans
  rw [smul_mulVec,smul_mulVec,mass_smul,mass_smul,Complex.norm_conj,hz,one_pow,one_mul,one_mul]
  simp only [Cloud.defect,conjTranspose_sub,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose] at h₁ h₂ ⊢
  linarith only [h₁,h₂,he]

end XY.Square.Strand
