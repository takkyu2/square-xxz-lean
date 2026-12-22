module

public import XXZ.FaintRoad

/-!
# Resolvent smoothing within the absolute energy cutoff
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

theorem right_inverse (p : Parameters) (L : ℕ) (u : Wave (Site L)) :
    ∃ v, v + free p L *ᵥ v = u := by
  have hin : Function.Injective ((1 + free p L) *ᵥ ·) := by
    intro v w h
    dsimp only at h
    let d := v-w
    have hd : (1+free p L) *ᵥ d = 0 := by rw [show d=v-w from rfl,mulVec_sub,h,sub_self]
    have he := congrArg (fun u => (br d u).re) hd
    rw [add_mulVec,one_mulVec,br_add,br_self,br_ev,br_zero,Complex.add_re,Complex.ofReal_re,
      Complex.zero_re] at he
    apply sub_eq_zero.mp
    funext σ
    by_contra hn
    have hi : 0 < mass d := mass_pos_at (σ:=σ) hn
    have hu := cost_nn p d
    unfold cost at hu
    linarith only [hi,he,hu]
  obtain ⟨v,hv⟩ := (mulVec_surjective_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp hin)) u
  exact ⟨v,by simpa only [add_mulVec,one_mulVec] using hv⟩

theorem smoothing (p : Parameters) (u : Wave (Site L)) :
    ∃ v, mass v ≤ mass u ∧ mass (v-u) ≤ cost p u ∧ mass (free p L *ᵥ v) ≤ cost p u := by
  obtain ⟨v,rfl⟩ := right_inverse p L u
  let H := free p L
  have he := cost_nn p v
  have hh := cost_nn p (H *ᵥ v)
  change 0 ≤ (ev v H).re at he
  change 0 ≤ (ev (H *ᵥ v) H).re at hh
  have hp : Hᴴ = H := (free_h p L).eq
  have hb : br v (H *ᵥ (H *ᵥ v)) = ↑(mass (H *ᵥ v)) := by
    have hu := br_adj H v (H *ᵥ v)
    rw [hp,br_self] at hu
    exact hu.symm
  have hs : mass (H *ᵥ v) ≤ cost p (v + H *ᵥ v) := by
    change _ ≤ (ev _ H).re
    rw [← br_ev,mulVec_add,add_br,br_add,br_add,br_ev,
      hb,br_self,br_ev]
    simp only [Complex.add_re,Complex.ofReal_re]
    linarith only [he,hh,mass_nonneg (H *ᵥ v)]
  refine ⟨v,?_,?_,hs⟩
  · change _ ≤ mass (v + H *ᵥ v)
    have h := br_self (v+H *ᵥ v)
    rw [add_br,br_add,br_add,br_self,br_flip (H *ᵥ v) v,br_self,br_ev] at h
    have hx := congrArg Complex.re h
    simp only [Complex.ofReal_re,Complex.add_re,Complex.conj_re] at hx
    linarith only [he,hx,mass_nonneg (H *ᵥ v)]
  · rw [show v-(v+free p L *ᵥ v) = (-1:ℂ) • (H *ᵥ v) by simp [H],mass_smul]
    simpa using hs

end XY.Square.Faint
