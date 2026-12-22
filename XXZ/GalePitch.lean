module

public import XXZ.GaleOffer

/-!
# Choosing the subwindow fraction independently of the height of the tree
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Gale

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable {g Q H : ℕ} [NeZero B] [NeZero g] [NeZero Q] [NeZero H]

def room (g Q : ℕ) : ℝ := 1/(2*g*Q)
def power (t K : ℝ) (g Q : ℕ) := room g Q*((K/2-t)/4)
def totalWishes (B g : ℕ) := g*B*(B^2*2)

theorem room_pos (g Q : ℕ) [NeZero g] [NeZero Q] : 0 < room g Q := by
  have hg : (0:ℝ)<g := by exact_mod_cast NeZero.pos g
  have hq : (0:ℝ)<Q := by exact_mod_cast NeZero.pos Q
  unfold room; positivity

theorem power_pos (hk : 2*t < K) (g Q : ℕ) [NeZero g] [NeZero Q] :
    0 < power t K g Q :=
  mul_pos (room_pos ..) (by linarith)

structure Pitch (K δ : ℝ) (B g Q H : ℕ) : Prop where
  roomFor : B^2*2 ≤ Q
  cost : 16*(B:ℝ)^3*K ≤ Q
  longer : 1 ≤ (g:ℝ)*Q*H*δ
  shorter : (g:ℝ)*Q*H*δ ≤ 2

omit [NeZero B] [NeZero H] in
theorem Pitch.time (h : Pitch K δ B g Q H) : 2*room g Q ≤ H*δ := by
  have hg : (0:ℝ)<g := by exact_mod_cast NeZero.pos g
  have hq : (0:ℝ)<Q := by exact_mod_cast NeZero.pos Q
  rw [room,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [h.longer]

omit [NeZero B] [NeZero H] [NeZero g] in
theorem Pitch.pay (h : Pitch K δ B g Q H) (hK : 0 < K) :
    ((g*B:ℕ):ℝ)*((B:ℝ)^2*2)*H*(2*(δ*K)) ≤ 1/2 := by
  have hq : (0:ℝ)<Q := by exact_mod_cast NeZero.pos Q
  rw [Nat.cast_mul]
  apply le_of_mul_le_mul_right _ hq
  have hr := mul_le_mul_of_nonneg_right h.shorter (show 0 ≤ (B:ℝ)^3*K by positivity)
  linarith [h.cost]

end XY.Square.Gale
