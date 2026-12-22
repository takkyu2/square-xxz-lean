module

public import XXZ.RillLines

/-!
# A frequency independent lower bound on the strip response kernel
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Rill

open Finset SwapTail Matrix Pass XY.Square.Tile
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}
  {A : Site L → ℝ} {G : Finset (Site L)} {H : ℕ}

def attempt (t K μ h E ν : ℝ) (G : Finset (Site L)) (ψ : Wave (Site L)) :=
  filterOp (gapOp t K μ h E L) ν *ᵥ (flow t G *ᵥ ψ)

theorem bound (ht : 0 < t) (hh : 0 < h) (hν : 0 < ν)
    (hg : FieldGround t K μ h E L ψ) (hr : modulus ψ = ψ) (hi : UniformWave ψ)
    (hG : 0 < (G.card:ℝ)) :
    t * (load ψ (Pass.corrector ψ (attempt t K μ h E ν G ψ)) G / G.card) ≤
      2*t*XY.G (inBox L ψ) - 2*(lines hg G).response ν := by
  rw [lines_response hg hν,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hG,sub_mul,
    div_mul_cancel₀ _ hG.ne',expand_all,contact hr hi,Pass.corrector]
  have he := force_eq G (Upper.everywhere ht.le hh hg) hr t (attempt t K μ h E ν G ψ)
  rw [attempt,br_adj,(filter_hermitian (gap_hermitian ..) hν).eq,br_ev] at he
  have hv := Pass.kinetic ht.le hh hg (attempt t K μ h E ν G ψ)
  have hp := mul_nonneg hh.le (sum_nonneg (s:=univ) (fun i _ =>
    debit_pos ψ (Pass.corrector ψ (attempt t K μ h E ν G ψ)) (flipPerm i)))
  unfold Pass.corrector at hp
  unfold attempt at hv hp ⊢
  linarith only [hv,he,hp,filter_energy (gap_hermitian ..) hg.nonneg hν (flow t G *ᵥ ψ)]

theorem finite (ht : 0 < t) (hk : |K| ≤ 2*t) (μ : ℝ) (hd : 0 < δ) (hc : 0 ≤ C) :
    ∃ B : ℕ, 0 < B ∧ ∃ b : ℝ, 0 < b ∧ ∀ᶠ k in atTop, ∀ {L h E} {ψ : Wave (Site L)},
      0 < h → h ≤ 1 → ∀ (hg : FieldGround t K μ h E L ψ),
      8*B ≤ L → B*Cut.len (k+1) ≤ L → 2*heightN B k ≤ L →
      Quiet ψ δ C (B*Cut.len (k+1)) → modulus ψ = ψ → UniformWave ψ → ∀ ν : ℝ, 0 < ν →
        b ≤ 2*t*XY.G (inBox L ψ) - 2*(lines hg (strip L (heightN B k))).response ν := by
  obtain ⟨B,hB,b,hb,hf⟩ := rigidity ht hk μ hd hc
  refine ⟨B,hB,t*b^2,by positivity,?_⟩
  filter_upwards [hf] with k h₁
  intro L h E ψ hh hh' hg hL hw hs hq hr hi ν hν
  have hl := Whirl.len_pos k
  have hp := strip_pos (L:=L) (H:=heightN B k) (by omega) (by unfold heightN; positivity)
  let g := Pass.corrector ψ (attempt t K μ h E ν (strip L (heightN B k)) ψ)
  have he := h₁ hh hh' hg hL hw hq (shear hB hs) (Real.sqrt_nonneg _) (strain_control hi g hp)
  apply le_trans _ (bound ht hh hν hg hr hi hp)
  have hv := pow_le_pow_left₀ hb.le he 2
  rw [Real.sq_sqrt (div_nonneg (load_nn ..) hp.le)] at hv
  exact mul_le_mul_of_nonneg_left hv ht.le

end XY.Square.Rill
