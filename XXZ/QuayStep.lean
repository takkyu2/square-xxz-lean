module

public import XXZ.QuayCost

/-!
# The cost of inheriting either of two defects through a binary refinement
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Quay

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

def inheritBad (h : Split p q) (Q E : q.Blocks → Story L N → Prop)
    (i : p.Blocks) (u : Story L N) := Q (h.up i) u ∨ E (h.up i) u

theorem step (h : Split p q) (Q E : q.Blocks → Story L N → Prop) (S : Finset p.Blocks)
    (u : Story L N) :
    (count (inheritBad h Q E) S u : ℝ) ≤
      8*(count Q (S.image h.up) u + (count E (S.image h.up) u:ℝ)) := by
  let T := ((S.image h.up).filter (fun i => Q i u)) ∪ ((S.image h.up).filter (fun i => E i u))
  have hb : count (inheritBad h Q E) S u ≤ (Bay.domain (Tower.next h (.unit q)) T).card := by
    apply card_le_card
    intro i hi
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    have he := mem_image_of_mem h.up hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases hx with hh|hh
    · exact mem_union_left _ (mem_filter.mpr ⟨he,hh⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨he,hh⟩)
  rw [Bay.domain_size,pow_one] at hb
  exact_mod_cast hb.trans (Nat.mul_le_mul_left _ (show T.card ≤
    count Q (S.image h.up) u + count E (S.image h.up) u from card_union_le ..))

end XY.Square.Quay
