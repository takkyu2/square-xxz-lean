module

public import XXZ.SailSum

/-!
# Charging recoverable targets to the time slice and long border crossings
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sail

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {T : Finset (Brook.Loop u)} {I : Finset M.p.Blocks}

def menu (M : Board L N) (W : Finset M.r.Blocks) (f : M.p.Blocks → Bool) (v : Story L N) :=
  ((univ.image fun x : Site L => loopAt v (0,x)) ∪ M.inventory W f v).powerset

theorem menu_mem (b : Bool) {T' : Finset (Brook.Loop v)}
    (h : Possible M u (picked M W f b u) v T') : T' ∈ menu M W f v := by
  apply mem_powerset.mpr
  intro l' hl'
  obtain ⟨l,hl,he⟩ := h.2 _ hl'
  rcases Cape.retained (mem_filter.mp hl).1 he.1 he.2 with ⟨x,hx⟩|hx
  · exact mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,hx⟩)
  exact mem_union_right _ hx

theorem menu_card (M : Board L N) (W : Finset M.r.Blocks) (f : M.p.Blocks → Bool)
    (v : Story L N) :
    ((menu M W f v).card:ℝ) ≤ Real.exp (volume L+(M.inventory W f v).card) := by
  let A := univ.image fun x : Site L => loopAt v (0,x)
  let B := M.inventory W f v
  have h : (A ∪ B).card ≤ Fintype.card (Site L) + B.card :=
    (card_union_le A B).trans (Nat.add_le_add_right (card_image_le.trans card_univ.le) _)
  have hb := Bay.selections (A ∪ B) (by norm_num : (0:ℝ) ≤ 1)
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one,one_mul] at hb
  exact hb.trans (Real.exp_le_exp.mpr (by unfold volume; exact_mod_cast h))

end XY.Square.Sail
