module

public import XXZ.DawnLevels

/-!
# Testing the smallest cells and pricing the comparison failures
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

variable {n B j : ℕ} {m e : ℝ} {W : Story L N → ℝ}

def Covered (n B j : ℕ) (m e a : ℝ) (W : Story L N → ℝ) (Z : ℝ) (p : Layout L N) :=
  ∃ (b : Layout L N) (A : Tags p), Sleet.Fits b n B ∧
    Rare W Z (131072*a*2^(2*j)) (fault m e A) ∧
    ∀ R : b.Blocks → Story L N → Prop, Rare W Z (8*a) (fun i u => ¬ R i u) →
      Collection R W Z a (2^j) A

theorem start (hw : ∀ x, 0 ≤ W x) (hz : 0 ≤ Z) (ha : 1 ≤ a)
    (he : e < m) (hf : Levels n B 0 m e a W Z) (hp : Sleet.Fits p n (scale B 0)) :
    Covered n B 0 m e a W Z p := by
  obtain ⟨A,hA⟩ := hf 0 le_rfl p hp
  refine ⟨p,A,by rwa [scale_zero] at hp,by simpa using hA,?_⟩
  intro R hR
  have hr : Rare W Z (8*a) (fault m e A) :=
    hA.restrict hw hz (by rw [pow_zero];linarith) (fun _ _ h => h)
  rw [pow_zero]
  exact ⟨Unit,inferInstance,inferInstance,seed p,by simp,samples_seed p,first_test hw hz ha he hr hR⟩

theorem reduce_label {X : Type} [Fintype X] {I : Type} {E : I → X → Prop}
    {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (hz : 0 ≤ Z) (ha : 1 ≤ a)
    {i : ℕ} (hi : 2*j ≤ i) (h : Rare w Z (131072*a*2^i) E) :
    Rare w Z (32768*(a*(2*↑(2^j:ℕ))^2)) E := by
  apply h.restrict hw hz _ (fun _ _ h => h)
  have he : (2:ℝ)^(2*j) ≤ (2:ℝ)^i := pow_le_pow_right₀ (by norm_num) hi
  push_cast
  rw [mul_comm 2 j,pow_mul] at he
  nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ a by linarith)]

end XY.Square.Dawn
