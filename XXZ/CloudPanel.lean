module

public import XXZ.CloudCompare

/-!
# Uniform one-step contraction for two arbitrary samples
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cloud

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}

def Inside (R : ℕ) (x : Site L) :=
  ∃ v : Cell, max v.1.natAbs v.2.natAbs ≤ R+2 ∧ x = project L v

theorem inside (y : Site R) (L : ℕ) : Inside R (windowMap L R y) := by
  refine ⟨liftSite R y,?_,rfl⟩
  simp only [liftSite,Function.Embedding.coeFn_mk,Int.natAbs_natCast]
  have h₁ := ZMod.val_lt y.1
  have h₂ := ZMod.val_lt y.2
  omega

structure Panel (p q : Parameters) (L R : ℕ) (s ε : ℝ) : Prop where
  fits : R ≤ L
  pos : 0 < s
  small : s ≤ ε^2/100
  unit : 0 < ε
  cap : ε ≤ 1
  ample : fee q / pop (Site R) ≤ s^8
  phase : ∀ v : Wave (Site L), mass v = 1 → Faint.cost q v ≤ s → ∀ x, Inside R x →
    ‖ev v (ladder x false)-ev v (ladder 0 false)‖ ≤ ε^2/200
  order : ∀ v : Wave (Site L), mass v = 1 → Faint.cost q v ≤ s →
    |mass (wide L R false *ᵥ v) - level p| ≤ ε

structure Sampled (q : Parameters) (R : ℕ) (s : ℝ) (f : J → Site L) : Prop where
  inj : Function.Injective f
  fits : ∀ i, Inside R (f i)
  ample : fee q / pop J ≤ s^8

theorem Panel.le (h : Panel p q L R s ε) : s ≤ ε := by
  nlinarith only [h.small,h.unit,mul_le_of_le_one_right h.unit.le h.cap]

theorem Panel.approx (h : Panel p q L R s ε) (hf : Sampled q R s f₁) :
    Shrinks q (sample f₁ false - wide L R false) (s^4) (ε^2) := by
  have hh : Tests q (sample f₁ false - wide L R false) s (ε^2/100) := by
    intro v hv hc
    have ht := h.phase v hv hc
    have h₁ := sample_mean v f₁ 0 (fun i => ht _ (hf.fits i))
    have h₂ := mean_bound (R:=R) v (fun y => ht _ (inside y L))
    rw [norm_sub_rev] at h₂
    rw [ev_sub]
    exact (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hu := h.le.trans h.cap
  have hd := diff_cost (f₂:=windowMap L R) hf.inj (embed h.fits).injective hf.ample h.ample
  have he := hh.shrinks h.pos h.small hu ((norm_sub_le ..).trans
    ((add_le_add (sample_le ..) (wide_norm ..)).trans (by norm_num)))
    (hd.trans (pow_le_pow_of_le_one h.pos.le hu (show (2:ℕ) ≤ 8 by decide)))
  rwa [show 100*(ε^2/100) = ε^2 by ring] at he

theorem step_cost (hf : Sampled q R s f₁) (hg : Sampled q R s f₂) (a : ℝ) (hh : |h| ≤ 1) :
    let P := defect a (sample f₁ false) (sample f₂ false)
    ‖adOp Pᴴ (adOp P (fieldOp q.1 q.2.1 q.2.2 h L))‖ ≤ s^8 := by
  apply (defect_cost hf.inj hg.inj _ _ _ _ hh).trans
  have h₁ := hf.ample
  have h₂ := hg.ample
  simp only [fee,div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

theorem Panel.step (h : Panel p q L R s ε) (hf : Sampled q R s f₁) (hg : Sampled q R s f₂) :
    Shrinks q (defect (level p) (sample f₁ false) (sample f₂ false)) (s^16) (300*ε) := by
  have hu := pow_le_of_le_one h.pos.le (h.le.trans h.cap) (show (4:ℕ) ≠ 0 by decide)
  have ht : Tests q (defect (level p) (sample f₁ false) (sample f₂ false)) (s^4) (3*ε) := by
    intro v hv hc
    exact transfer_test h.unit (wide_norm ..) (sample_le ..) hv (h.order v hv (hc.trans hu))
      (h.approx hf v hv hc) (h.approx hg v hv hc)
  rw [show s^16 = (s^4)^4 by ring,show 300*ε = 100*(3*ε) by ring]
  apply ht.shrinks (pow_pos h.pos _) (by linarith only [hu,h.le,h.unit])
    (hu.trans (h.le.trans h.cap)) (defect_le (level_nn _) (level_le _) (sample_le ..) (sample_le ..))
  rw [free_delta,← pow_mul]
  exact step_cost hf hg _ (by norm_num)

end XY.Square.Cloud
