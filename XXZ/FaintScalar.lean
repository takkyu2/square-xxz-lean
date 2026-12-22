module

public import XXZ.FaintAt

/-!
# Concentration of the two collective ladders when their real mean is maximal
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
variable {N : ι → ℕ}

theorem Scope.scalar (h : Scope l N) (ht : 0 < p.1)
    (hu : Soft l α) (hv : ∀ᶠ i in F, mass (α i) = 1)
    (hm : Tendsto (fun i => (ev (α i) (avg l N i)).re) F (𝓝 (half p))) :
    Tiny l (fun i => avg l N i *ᵥ α i - (half p:ℂ) • α i) ∧
    Tiny l (fun i => (avg l N i)ᴴ *ᵥ α i - (half p:ℂ) • α i) := by
  have hz := hm.const_mul (2*half p)
  have hd := h.ratio 2
  have go (j : Bool) :
      Tiny l (fun i => (if j then (avg l N i)ᴴ else avg l N i) *ᵥ α i - (half p:ℂ) • α i) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have ha : half p ^ 2 < half p ^ 2 + ε/3 := lt_add_of_pos_right _ (by positivity)
    filter_upwards [h.ceiling hu hv ht ha,h.inj,hv,hd.eventually
      (gt_mem_nhds (show 0 < ε/3 by positivity)),
      hz.eventually (lt_mem_nhds (sub_lt_self _ (show 0 < ε/3 by positivity)))]
      with i hi hj hk hl hh
    have hx := Tower.reverse (Tower.normal hj) (α i)
    rw [hk,mul_one] at hx
    change mass ((avg l N i)ᴴ *ᵥ α i) ≤ mass (avg l N i *ᵥ α i) + _ at hx
    change 2 / volume (N i) < ε/3 at hl
    change 2*half p * half p - ε/3 < 2*half p*(ev (α i) (avg l N i)).re at hh
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (mass_nonneg _)]
    have heq := shifted_mass (if j then (avg l N i)ᴴ else avg l N i) (α i) (half p)
    rw [sub_mulVec,smul_mulVec,one_mulVec,hk,mul_one] at heq
    rw [heq]
    split
    · rw [ev_adjoint,Complex.conj_re]
      linarith only [hi,hx,hl,hh]
    linarith only [hi,he,hh]
  exact ⟨go false,go true⟩

end XY.Square.Faint
