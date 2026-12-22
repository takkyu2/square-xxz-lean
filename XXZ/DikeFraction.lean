module

public import XXZ.DikeTest

/-!
# A uniform lower bound for any prescribed pattern on a small set of bits
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dike

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Shoal Frost Disk Pier Brook Ice Sleet
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {r : ℕ} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

def odds (P : X → Prop) := uniform fun x => if P x then 1 else 0

theorem odds_eq (P : X → Prop) :
    odds P = (Brook.tally P:ℝ)/Fintype.card X := by
  simp only [odds,uniform,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Brook.tally]

theorem pattern (A : Finset X) (hA : A.card ≤ B) (g : X → Bool) {P : (X → Bool) → Prop}
    (h : ∀ f, (∀ x ∈ A, f x = g x) → P f) : 1/(2:ℝ)^B ≤ odds P := by
  let T := univ.filter P
  let set (f : X → Bool) (x : X) := if x ∈ A then g x else f x
  have hs (f) : set f ∈ T := mem_filter.mpr ⟨mem_univ _,h _ (fun x hx => ite_eq_left hx)⟩
  let j (f : X → Bool) : ↥T × (↥A → Bool) := (⟨set f,hs f⟩,fun x => f x)
  have hj : Function.Injective j := by
    intro f r he
    funext x
    by_cases hx : x ∈ A
    · exact congrFun (congrArg Prod.snd he) ⟨x,hx⟩
    have hk : set f x = set r x := congrFun (congrArg (fun z => z.1.val) he) x
    simpa [set,hx] using hk
  have hc := Fintype.card_le_of_injective j hj
  rw [Fintype.card_prod,Fintype.card_coe,← Nat.card_eq_fintype_card (α:=↥A → Bool),
    Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_bool,Fintype.card_coe] at hc
  have hn : 0 < (Fintype.card (X → Bool):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [odds_eq,div_le_div_iff₀ (by positivity) hn,one_mul]
  exact_mod_cast hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hA))

end XY.Square.Dike
