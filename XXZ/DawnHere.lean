module

public import XXZ.DawnSize

/-!
# Rates and independent size and temperature thresholds for the inspection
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

variable {m e : ℝ} {n B j : ℕ} [NeZero B]

def Local (n B k : ℕ) [NeZero n] [NeZero B] (m e c : ℝ) (W : Story L N → ℝ) (Z : ℝ) :=
  ∀ p : Layout L N, Sleet.Fits p n (scale B k) →
    Rare W Z (c*scale B k) (trouble n (scale B k) m e p)

theorem Ready.rate (h : Ready t K m e a c B) (k : ℕ) :
    131072*a*2^k ≤ c*(scale B k:ℝ)/27-Real.log 2 := by
  have hv : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hu := mul_le_mul_of_nonneg_right h.2.1 (show 0 ≤ (2:ℝ)^k by positivity)
  simp only [scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith [one_le_mul_of_one_le_of_one_le h.1 hv,
    Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

def Handles (t K m e a : ℝ) (B j : ℕ) [NeZero B] :=
  ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ᶠ L : ℕ in atTop, ∀ β : ℝ, b₀ ≤ β →
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (n : ℕ) [NeZero n],
      Tempo β N n → Levels n B j m e a
        (Crown.weight t K (Disk.dt N * β) (L:=L) (n:=N)) (Crown.moment t K 0 β L)

theorem Ready.here (h : Ready t K m e a c B) (ht : 0 < t) (hk : 2*t < K)
    (hc : 0 < c) (hb : 0 < β) [NeZero n] {k : ℕ}
    (hl : Local n B k m e c (Crown.weight t K (Disk.dt N * β) (L:=L) (n:=N))
      (Crown.moment t K 0 β L)) (p : Layout L N) (hp : Sleet.Fits p n (scale B k)) :
    ∃ A : Tags p, Rare (Crown.weight t K (Disk.dt N * β)) (Crown.moment t K 0 β L)
      (131072*a*2^k) (fault m e A) := by
  have hw (u : Story L N) := (Crown.weight_pos ht hk (Frost.dtpos hb N) u).le
  have hz := (Crown.moment_pos t K 0 β L).le
  exact ⟨_,(fault_rare hp hw hz (by positivity) (hl p hp)).restrict hw hz
    (h.rate k) (fun _ _ hu => hu)⟩

end XY.Square.Dawn
