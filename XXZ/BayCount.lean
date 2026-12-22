module

public import XXZ.BayUnique

/-!
# Counting admissible fields at fixed defect support
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bay

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {s : Tower k p q} {a : Tower j q r} {D W : Finset r.Blocks}
  {b : Brook.Loop u → Bool} {G : r.Blocks → Component u} {f : p.Blocks → Bool}
  {g : q.Blocks → Bool}

variable {H : Finset p.Blocks} {A : p.Blocks → Prop} {t : Tower k p q} {V : Finset q.Blocks}
  {f' : p.Blocks → Bool}

theorem field_count (s : Tower k p q) (V : Finset q.Blocks) (H : Finset p.Blocks) :
    (fields p (Shore.inside s V) H).card ≤ 2^V.card * 8^H.card := by
  rw [← card_image_of_injOn (key_inj s V H)]
  refine (card_le_univ _).trans_eq ?_
  simp [Dir]

def domain (s : Tower k p q) (V : Finset q.Blocks) :=
  univ.filter (Shore.inside s V)

theorem domain_size (s : Tower k p q) (V : Finset q.Blocks) :
    (domain s V).card = 8^k * V.card := by
  have hd : Brook.tally (fun i => i ∈ V) = V.card := by simp [Brook.tally]
  rw [← hd,← s.units]
  rfl

end XY.Square.Bay
