module

public import XXZ.PassAverage

/-!
# Uniform positive lower bound at every strictly positive probe frequency
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pass

open Finset SwapTail Matrix
open scoped ComplexOrder
open XY.Square.Tile

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}
  {d₀ : ℕ} {u₀ v₀ : Point}
  {ν : ℝ} {v w : Wave (Site L)}

theorem fee_control (ht : 0 < t) (hh : 0 < h) (hi : UniformWave ψ) (hv : invariant g)
    (hb : 0 < b)
    (hf : ∀ a : ℝ, 0 ≤ a → (∀ i, strain ψ g i ≤ a^2) →
      (∀ x, h*debit ψ g (flipPerm x) ≤ a^2) → b ≤ a) :
    min t 1 * b^2 ≤ fee t h ψ g / volume L := by
  let m := min t 1
  have hm : 0 < m := lt_min ht one_pos
  let z := fee t h ψ g / volume L
  have he : z = t * (strain ψ g (0,true) + strain ψ g (0,false)) + h * debit ψ g (flipPerm 0) :=
    average hi hv _ _
  have ht' := strain_nn ψ g (0,true)
  have hf' := strain_nn ψ g (0,false)
  have hh' := mul_nonneg hh.le (debit_pos ψ g (flipPerm 0))
  have hz : 0 ≤ z := he.symm ▸ add_nonneg (mul_nonneg ht.le (add_nonneg ht' hf')) hh'
  have hr : (Real.sqrt (z/m))^2 = z/m := Real.sq_sqrt (div_nonneg hz hm.le)
  have hl : b ≤ Real.sqrt (z/m) := by
    apply hf _ (Real.sqrt_nonneg _)
    · rintro ⟨x,k⟩
      rw [hr,le_div_iff₀ hm,mul_comm,← strain_shift hi hv,he]
      apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (strain_nn ..))
      apply le_add_of_le_of_nonneg _ hh'
      apply mul_le_mul_of_nonneg_left _ ht.le
      cases k
      · exact le_add_of_nonneg_left ht'
      exact le_add_of_nonneg_right hf'
    intro x
    rw [hr,le_div_iff₀ hm,← debit_shift hi hv,he]
    exact (mul_le_of_le_one_right hh' (min_le_right ..)).trans
      (le_add_of_nonneg_left (mul_nonneg ht.le (add_nonneg ht' hf')))
  have hu := pow_le_pow_left₀ hb.le hl 2
  rw [hr,le_div_iff₀ hm,mul_comm] at hu
  exact hu

theorem finite (ht : 0 < t) (hk : |K| ≤ 2*t) (μ : ℝ) (hd : 0 < δ) (hc : 0 ≤ C) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop, ∀ {L h E} {ψ : Wave (Site L)},
      0 < h → h ≤ 1 → ∀ (hg : FieldGround t K μ h E L ψ), 1 ≤ (2:ℝ)^N*h →
      Bootstrap.pad N ≤ L → Quiet ψ δ C (Bootstrap.pad N) → modulus ψ = ψ →
      UniformWave ψ → ∀ ν : ℝ, 0 < ν →
        b ≤ 2*t*G (inBox L ψ) - 2*(hg.lines false).response ν := by
  obtain ⟨b,hb,hf⟩ := rigidity ht hk μ hd hc
  refine ⟨min t 1 * b^2,mul_pos (lt_min ht one_pos) (by positivity),?_⟩
  filter_upwards [hf] with N hN
  intro L h E ψ hh hh' hg h₀ hL hq hr hi ν hν
  apply le_trans _ (fee_bound ht hh hν hg hr hi)
  exact fee_control ht hh hi (inv_corrector hi (uniform_trial hi t K μ h E ν)) hb
    fun _ => hN hh hh' hg h₀ hL hq

end XY.Square.Pass
