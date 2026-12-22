module

public import XXZ.DawnEntropy

/-!
# Compatible labels at finitely many dyadic scales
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

variable {n B j : ℕ} {m e : ℝ}
  {W : Story L N → ℝ}

def scale (B k : ℕ) := 2^k * B

instance [NeZero B] (k : ℕ) : NeZero (scale B k) := ⟨Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) (NeZero.ne B)⟩

theorem scale_zero (B : ℕ) : scale B 0 = B := by simp [scale]

theorem scale_succ (B k : ℕ) : scale B (k+1) = 2*scale B k := by
  rw [scale,scale,pow_succ']; ring

theorem scale_even (B k : ℕ) : scale B (2*k) = (2^k)^2*B := by
  rw [scale,mul_comm 2 k,pow_mul]

omit [NeZero N] in
theorem split_layout (hr : Sleet.Fits r n (scale B (j+1))) :
    ∃ q, Sleet.Fits q n (scale B j) ∧ Split q r := by
  have hd : scale B j ∣ scale B (j+1) := by rw [scale_succ]; exact dvd_mul_left ..
  obtain ⟨q,hq⟩ := (hr.room.refine hd).layout
  refine ⟨q,hq,?_⟩
  rw [scale_succ] at hr
  exact ⟨by rw [narrow,hq.time,hr.time];ring,by rw [narrow,hq.x,hr.x],by rw [narrow,hq.y,hr.y]⟩

def Levels (n B i : ℕ) (m e a : ℝ) (W : Story L N → ℝ) (Z : ℝ) :=
  ∀ k ≤ i, ∀ p : Layout L N, Sleet.Fits p n (scale B k) →
    ∃ A : Tags p, Rare W Z (131072*a*2^k) (fault m e A)

theorem Levels.limit {i : ℕ} (hh : Levels n B j m e a W Z) (h : i ≤ j) :
    Levels n B i m e a W Z := fun k hk => hh k (hk.trans h)

end XY.Square.Dawn
