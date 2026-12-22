module

public import XXZ.MoorKit

/-!
# The initial passage rate without conditioning on a path
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

variable [NeZero B] [NeZero H]

theorem shortfall (h : Kit M B H c) (hp : Sleet.Fits p M.n B) :
    Rare M.weight M.norm exponent
      (Keel.breaks M p B 1 (M.m-19*M.e) (charge (h.frame hp) M B c)) := by
  obtain ⟨l,hl⟩ := h.even
  have ht : p.t.width=2*l := by rw [hp.time,hl,two_mul]
  have ha := fee_nn exp_pos.le
  have h₁ : Rare M.weight M.norm (fee exponent)
      (fun _ : p.Blocks => fun u => ¬light M.mesh c u) := by
    have he := Kite.identity h.scale.toLab
    exact Sun.lightly M.total (by norm_num) (by linarith [M.scene.hd]) M.scene.hb ha hp
      ⟨he.ge,by linarith [Nat.cast_nonneg (α:=ℝ) N]⟩ h.idle
  have h₂ := Spar.rare hp ht h.fine h.scale.exactTime ha h.size.cost
  have hc : Real.log (Fintype.card (Fin (B^16*B))) ≤ Kite.rate B M.e := by
    rw [Fintype.card_fin,← pow_succ,Nat.cast_pow,Real.log_pow]
    push_cast; exact h.size.samples
  have h₃ : Rare M.weight M.norm (fee exponent) (shallow (h.frame hp) M.e) :=
    (Kite.samples h.scale hp (first (h.frame hp)) hc).restrict M.hw M.hz h.size.rate (fun _ _ => id)
  have h₄ := rare hp (h.frame hp) h.cost h.size.wide h.axis ha h.size.ticks
  have hh := odds exp_pos.le h₁ h₂ h₃ h₄
  exact hh.restrict M.hw M.hz le_rfl
    (fun _ _ => paid hp ((by decide : 2 ≤ 64).trans h.size.wide) h.amount h.size.reserve
      h.scale.low ht h.wide)

end XY.Square.Moor
