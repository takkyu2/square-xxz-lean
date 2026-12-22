module

public import XXZ.KiteInstant

/-!
# Reflected families of time samples
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Kite

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Frost Disk Port
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {timesAt : Y → Fin p.t.width}

def slices (p : Layout L N) (timesAt : Y → Fin p.t.width) (z : Y × Bool) := choice p (timesAt z.1) z.2

omit [Fintype Y] [NeZero N] in
theorem slices_iff (v : p.Inner → Bool) :
    fails (slices p timesAt) a v ↔ ∃ j, fails (choice p (timesAt j)) a v := by
  constructor
  · rintro ⟨⟨i,b⟩,he⟩
    exact ⟨i,b,he⟩
  rintro ⟨i,b,he⟩
  exact ⟨(i,b),he⟩

omit [Fintype Y] [NeZero N] in
theorem closed (p : Layout L N) (timesAt : Y → Fin p.t.width) (a : ℝ) :
    p.Symmetric (fails (slices p timesAt) a) := by
  have hh (w : p.Inner → p.Inner) (h : ∀ j, p.Respect (fails (choice p (timesAt j)) a) w) :
      p.Respect (fails (slices p timesAt) a) w := by
    intro v
    rw [slices_iff,slices_iff]
    exact exists_congr fun j => h j v
  exact ⟨hh _ (fun j => (sym ..).row),hh _ (fun j => (sym ..).column),
    hh _ (fun j => (sym ..).time)⟩

omit [Fintype Y] in
theorem slices_good {u : Story L N} (r : Component u) (j : p.Blocks)
    (h : ¬oddity p (slices p timesAt) a j u) (k : Y) :
    share p u r j ≤ slice p u r j (timesAt k) + a := by
  refine slice_le _ _ _ ?_
  rintro ⟨b,s,he⟩
  exact h ⟨(k,b),s,he⟩

end XY.Square.Kite
