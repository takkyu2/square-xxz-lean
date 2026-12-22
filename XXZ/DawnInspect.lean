module

public import XXZ.DawnStart

/-!
# A family of simultaneous tests for any separated set of boxes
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

theorem inspect (hw : ∀ x, 0 ≤ W x) (hz : 0 ≤ Z) (ha : 1 ≤ a)
    (he : 0 < e) (hm : 9*e < m) (hf : Levels n B (2*j) m e a W Z)
    (hr : Sleet.Fits r n (scale B (2*j))) : Covered n B j m e a W Z r := by
  induction j generalizing r with
  | zero => exact start hw hz ha (by linarith) hf hr
  | succ j ih =>
    rw [Nat.mul_succ] at hr hf
    obtain ⟨q,hq,d⟩ := split_layout hr
    obtain ⟨p,hp,h⟩ := split_layout hq
    obtain ⟨b,A,hb,hA,ht⟩ := ih (hf.limit (by omega)) hp
    obtain ⟨D,hD⟩ := hf (2*j+1) (by omega) q hq
    obtain ⟨F,hF⟩ := hf _ le_rfl r hr
    unfold Covered
    rw [Nat.mul_succ]
    refine ⟨b,F,hb,hF,?_⟩
    intro R hR
    have h₁ := reduce_label hw hz ha (j:=j) le_rfl hA
    have h₂ := reduce_label hw hz ha (j:=j) (by omega) hD
    have h₃ := reduce_label hw hz ha (j:=j) (by omega) hF
    have hu : 1 ≤ a * (2 * ↑(2 ^ j : ℕ)) ^ 2 :=
      one_le_mul_of_one_le_of_one_le ha (one_le_pow₀
        (one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast (show 1 ≤ (2:ℕ)^j from one_le_pow₀ (by norm_num)))))
    rw [pow_succ']
    exact (ht R hR).grow hw hz ha (by exact (show 1 ≤ (2:ℕ)^j from one_le_pow₀ (by norm_num))) hm
      (flicker_rare h d hw hz hu h₁ h₂ h₃)

end XY.Square.Dawn
