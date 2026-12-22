module

public import XXZ.CrewSpace

/-!
# Weight per prescribed turn and per prescribed joining bond
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crew

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {V : Story L N} {i r : Fin N} {m : Record L}

variable {J : Finset (Ticket L N)} {a b : Ticket L N}

variable [NeZero B] [NeZero G]

def factor (B G : ℕ) := 1/(8*(B:ℝ)^16*G)
def per (B G : ℕ) := (factor B G)^G

theorem factor_pos (B G : ℕ) [NeZero B] [NeZero G] : 0 < factor B G := by
  have := NeZero.pos B; have := NeZero.pos G
  unfold factor; positivity

theorem factor_le (B G : ℕ) [NeZero B] [NeZero G] : factor B G ≤ 1 := by
  have hx : (1:ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  have hy : (1:ℝ) ≤ G := by exact_mod_cast NeZero.pos G
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ hx)) hy) |>.trans_eq (by norm_num)

theorem per_pos (B G : ℕ) [NeZero B] [NeZero G] : 0 < per B G :=
  pow_pos (factor_pos ..) _

theorem per_le (B G : ℕ) [NeZero B] [NeZero G] : per B G ≤ 1 :=
  pow_le_one₀ (factor_pos ..).le (factor_le ..)

theorem value (k : Bench M B G D) (a : Ticket L N) :
    gain M D a = factor B G * (if a.1.2 then 1 else M.d) := by
  have hs := k.cost
  rw [Nat.cast_mul] at hs
  have h₁ := NeZero.pos B
  have h₂ := NeZero.pos G
  rw [gain,Crown.rate,factor]
  cases a.1.2 <;> simp <;> field_simp <;> nlinarith [congrArg (· * M.d) hs]

end XY.Square.Crew
