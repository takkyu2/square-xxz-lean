module

public import XXZ.FaintAction

/-!
# Testing the scalar action against the modulus of a collective perturbation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Faint

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator ComplexOrder
open Pin Pulse.Iso

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι κ : Type} {F : Filter ι} {G : Filter κ}
variable {l : Road F p} {α β γ : Vecs l} {A₁ B₁ : Ops l} {j₁ j₂ : Pts l}

theorem Mild.add (h : Mild l α) (g : Mild l β) : Mild l (fun i => α i + β i) := by
  obtain ⟨u,hu,h₁⟩ := h
  obtain ⟨v,hv,h₂⟩ := g
  refine ⟨_,hu.add hv,?_⟩
  have hd := h₁.add h₂
  unfold Tiny at hd ⊢
  refine hd.congr' (Eventually.of_forall ?_)
  intro i
  exact congrArg mass (sub_add_sub_comm ..)

theorem Mild.smul (h : Mild l α) (z : ℂ) : Mild l (fun i => z • α i) := by
  obtain ⟨u,hu,h₁⟩ := h
  exact ⟨_,hu.smul z,by simpa only [smul_sub] using h₁.smul z⟩

theorem Tiny.abs (h : Tiny l (fun i => α i - β i)) :
    Tiny l (fun i => modulus (α i) - modulus (β i)) := by
  refine squeeze_zero (fun _ => mass_nonneg _) (fun i => ?_) h
  refine sum_le_sum fun σ _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  dsimp only
  rw [Pi.sub_apply,Pi.sub_apply,modulus,modulus,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_norm_sub_norm_le _ _

theorem Bloom.test (h : Bloom l α) (ht : 0 < p.1) (hm : 0 < half p)
    (hb : Mild l β) (x : Cell) :
    Tendsto (fun i => (br (modulus (β i)) (ladder (l.loc x i) false *ᵥ α i)).re -
      half p * (br (modulus (β i)) (α i)).re) F (𝓝 0) := by
  obtain ⟨γ,hγ,hd⟩ := hb
  have ha := h.scalar ht hm hγ.abs
    (Eventually.of_forall fun i σ => Complex.conj_ofReal _) x
  have h₁ := real_limit (hd.abs.pair (h.soft.small.map (A₁:=fun i => ladder (l.loc x i) false)
    (D:=1) (Eventually.of_forall fun _ => ladder_op_norm ..)))
  have h₂ := real_limit (hd.abs.pair h.soft.small)
  have hh := (ha.sub h₁).add (h₂.const_mul (half p))
  simp only [sub_br,Complex.sub_re,Complex.zero_re,mul_zero,add_zero,sub_zero] at hh
  refine hh.congr fun i => ?_
  ring

end XY.Square.Faint
