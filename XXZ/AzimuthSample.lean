module

public import XXZ.AzimuthAcross

/-!
# All sufficiently large samples obey the depth calculus on the full Fock space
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

def Many (δ : ℝ) (P : Op (Site L)) : Prop :=
  ∃ (J : Type) (_hJ : Fintype J) (_hJ' : Nonempty J) (f : J → Site L) (d : Bool),
    Function.Injective f ∧ 2 / pop J ≤ δ ∧ P = Cloud.sample f d

theorem Many.adj (h : Many δ P) : Many δ Pᴴ := by
  obtain ⟨J,hj,hJ,f,d,h₁,h₂,rfl⟩ := h
  exact ⟨J,hj,hJ,f,!d,h₁,h₂,sample_adj ..⟩

theorem Many.le (h : Many δ P) : ‖P‖ ≤ 1 := by
  obtain ⟨J,hj,hJ,f,d,-,-,rfl⟩ := h
  exact Cloud.sample_le ..

theorem sample_rules (hδ : 0 ≤ δ) (hh : |h| ≤ 1) (q : Parameters) (E : ℝ) (L : ℕ) :
    System (Many δ) (gapOp q.1 q.2.1 q.2.2 h E L) (Cloud.fee q) δ := by
  have hc := XY.Square.Near.positive q.1 q.2.1 q.2.2
  have he (B : Op (Site L)) : adOp B (gapOp q.1 q.2.1 q.2.2 h E L) =
      adOp B (fieldOp q.1 q.2.1 q.2.2 h L) := by
    rw [ad_swap,ad_field,ad_swap,neg_neg]
  refine ⟨fun _ ha => ha.adj,(fee_pos q).le,hδ,?_,?_,?_⟩
  · rintro _ ⟨J,hj,hJ,f,d,-,-,rfl⟩
    rw [he]
    exact (sample_first f _ _ _ hh d).trans (by unfold Cloud.fee; linarith only [hc])
  · rintro _ _ ⟨J,hj,hJ,f,d,hf,hd,rfl⟩ ⟨Y,hy,hY,g,e,-,-,rfl⟩
    exact (sample_comm hf g d e).trans hd
  rintro _ _ ⟨J,hj,hJ,f,d,hf,hd,rfl⟩ ⟨Y,hy,hY,g,e,-,-,rfl⟩
  rw [he]
  apply (sample_second hf g _ _ _ hh d e).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (fee_pos q).le)
  rw [Cloud.fee,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hc]) (pop_pos J).le

theorem close_of_panel (hp : Panel p q L R s ε) (hf : Sampled q R s f₁)
    (he : 8*ε ≤ Cloud.level p) (hw : mass ψ = 1) (hc : Faint.cost q ψ ≤ s^4) :
    Close (Cloud.sample f₁ false) (wide L R false) ψ (Cloud.level p/2) := by
  have hu := hp.unit
  have h₁ := hp.approx hf ψ hw hc
  have h₂ := hp.order ψ hw (hc.trans
    (pow_le_of_le_one hp.pos.le (hp.le.trans hp.cap) (by decide : (4:ℕ) ≠ 0)))
  have h₃ := close_inner hw (Cloud.sample_le f₁ false) (wide_norm ..) hu h₁ h₁
  rw [ev_square,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h₃
  refine ⟨by linarith,by linarith only [hu,he,(abs_le.mp h₂).1,(abs_le.mp h₃).1],
    by linarith only [he,hu,(abs_le.mp h₂).1],?_⟩
  exact (Real.sqrt_le_sqrt h₁).trans ((Real.sqrt_sq hu.le).le.trans (by linarith))

end XY.Square.Azimuth
