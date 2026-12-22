module

public import XXZ.FaintTiny

/-!
# Small double commutators preserve the low-energy space up to vanishing norm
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

def Mild (l : Road F p) (α : Vecs l) :=
  ∃ β : Vecs l, Soft l β ∧ Tiny l (fun i => β i - α i)

theorem real_limit {g : ι → ℂ} {z : ℂ} (h : Tendsto g F (𝓝 z)) :
    Tendsto (fun i => (g i).re) F (𝓝 z.re) := (Complex.continuous_re.tendsto z).comp h

theorem correcting (H A : Op X) (v : Wave X) (hh : H.IsHermitian) :
    (ev (A *ᵥ v) H).re + (ev (Aᴴ *ᵥ v) H).re ≤
      ‖adOp Aᴴ (adOp A H)‖*mass v + (br ((Aᴴ*A) *ᵥ v) (H *ᵥ v)).re +
      (br ((A*Aᴴ) *ᵥ v) (H *ᵥ v)).re := by
  have he := Pulse.val_norm v (-adOp Aᴴ (adOp A H))
  have hi : -adOp Aᴴ (adOp A H) = Aᴴ*H*A + A*H*Aᴴ - Aᴴ*A*H - H*(A*Aᴴ) := by
    unfold adOp
    noncomm_ring
  rw [Pulse.val,norm_neg,hi,ev_sub,ev_sub,ev_add,
    ← br_ev v (Aᴴ*A*H),← br_ev v (H*(A*Aᴴ)),← mulVec_mulVec,← mulVec_mulVec,
    Complex.sub_re,Complex.sub_re,Complex.add_re] at he
  rw [ev_post,ev_post,conjTranspose_conjTranspose,br_adj (Aᴴ*A),conjTranspose_mul,conjTranspose_conjTranspose,
    br_flip ((A*Aᴴ) *ᵥ v),Complex.conj_re,br_adj H,hh.eq]
  simp only [← mulVec_mulVec] at he ⊢
  linarith only [he]

theorem Soft.map (h : Soft l α) (ha : ∀ᶠ i in F, ‖A₁ i‖ ≤ D)
    (hc : Tendsto (fun i => ‖adOp (A₁ i)ᴴ (adOp (A₁ i) (free (l.z i) (l.L i)))‖) F (𝓝 0)) :
    Mild l (fun i => A₁ i *ᵥ α i) := by
  obtain ⟨β,hb,hd,hq⟩ := h.smoothing
  refine ⟨fun i => A₁ i *ᵥ β i,⟨hb.map ha,?_⟩,?_⟩
  · have hh : ∀ᶠ i in F, ‖(A₁ i)ᴴ‖ ≤ D := ha.mono fun _ hi => by
      rwa [← star_eq_conjTranspose,norm_star]
    have he := real_limit (((hb.map ha).map (A₁:=fun i => (A₁ i)ᴴ) hh).pair hq)
    have hf := real_limit (((hb.map (A₁:=fun i => (A₁ i)ᴴ) hh).map ha).pair hq)
    obtain ⟨b,_,hu⟩ := hb.bound
    have hl := ((hc.mul_const b).add he).add hf
    simp only [zero_mul,Complex.zero_re,add_zero] at hl
    refine squeeze_zero' (Eventually.of_forall fun i => cost_nn ..) ?_ hl
    filter_upwards [hu] with i hi
    have hx := correcting _ (A₁ i) (β i) (free_h (l.z i) (l.L i))
    rw [← mulVec_mulVec,← mulVec_mulVec] at hx
    exact (le_add_of_nonneg_right (cost_nn _ _)).trans
      (hx.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) le_rfl) le_rfl))
  simpa only [mulVec_sub] using hd.map ha

end XY.Square.Faint
