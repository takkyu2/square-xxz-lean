module

public import XXZ.TideSpan

/-!
# The local step cost is time plus the number of turns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable (ho : 2 ∣ L+3) (u : Story L N) (δ : ℝ)

def weight (z : Mark L N) := δ + if z.2 = (Coil.forward ho u z).2 then 0 else (1:ℝ)

theorem weight_nn (hd : 0 ≤ δ) (z : Mark L N) : 0 ≤ weight ho u δ z := by
  unfold weight
  split <;> positivity

theorem flat (z : Mark L N) (hx : z.2 = (Coil.forward ho u z).2) (d : Bool) :
    vector ho u z (some d) = 0 := by
  have he := (congrArg Prod.snd (hop ho u z).loc).trans hx.symm
  have hs : |vector ho u z (some d)| < (↑(L+3:ℕ):ℤ) :=
    ((hop ho u z).small _).trans_lt (by omega)
  cases d
  · exact slide_fixed (x:=z.2.1) (Prod.mk.inj he).1 hs
  exact slide_fixed (x:=z.2.2) (Prod.mk.inj he).2 hs

def factor : Dir → ℝ
  | none => δ
  | some _ => 1

theorem factor_nn (hd : 0 ≤ δ) (d : Dir) : 0 ≤ factor δ d := by cases d <;> simp [factor,hd]

theorem weight_le (hd : 0 ≤ δ) (z : Mark L N) (d : Dir) :
    factor δ d * |(vector ho u z d:ℝ)| ≤ weight ho u δ z := by
  have hs : |(vector ho u z d:ℝ)| ≤ 1 := by exact_mod_cast (hop ho u z).small d
  unfold weight
  split
  · rename_i hx
    cases d with
    | none => exact (mul_le_of_le_one_right hd hs).trans_eq (add_zero δ).symm
    | some d => simp [flat ho u z hx,hd]
  exact (mul_le_of_le_one_right (factor_nn δ hd d) hs).trans (by
    cases d <;> simp [factor,hd])

end XY.Square.Tide
