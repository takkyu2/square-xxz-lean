module

public import XXZ.FacetUnique

/-!
# Consistent labels in adjacent boxes with small conditional error
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {D X Y : Type} [Fintype D] [Fintype X] [Fintype Y]
variable {a m ε : ℝ}

variable {q : X → D} {p : Y → D} {i : D} [Nonempty X]

structure Precision (m ε : ℝ) : Prop where
  pos : 0 < ε
  apart : 3*ε < 2*m
  small : ε < (m-ε)^2/2

def tag (ε : ℝ) (q : X → D) : D :=
  @Classical.epsilon D (Nonempty.map q inferInstance) fun i => ε < fraction q i

structure Dominant (m ε : ℝ) (q : X → D) : Prop where
  almost : |fraction q (tag ε q)-m| ≤ ε
  small : ∀ i : D, i ≠ tag ε q → fraction q i ≤ ε

theorem Stable.tag_big (hs : Stable m ε q) (hp : Precision m ε) :
    ε < fraction q (tag ε q) := by
  obtain ⟨i,hi⟩ := hs.large (show 0 ≤ m-ε by linarith [hp.pos,hp.apart]) le_rfl
    (hp.pos.trans hp.small)
  exact Classical.epsilon_spec (p:=fun i => ε < fraction q i) ⟨i,hp.small.trans_le hi⟩

theorem Stable.dominant (hs : Stable m ε q) (hp : Precision m ε) : Dominant m ε q := by
  have ht := hs.tag_big hp
  exact ⟨hs.precise ht,fun _ hi => le_of_not_gt fun h =>
    hi (hs.unique hp.apart hp.pos.le h ht)⟩

theorem Stable.matching [Nonempty Y] (hs : Stable m ε q) (hk : Stable m ε p)
    (hp : Precision m ε) (hc : Close ε q p) : tag ε q = tag ε p :=
  hs.same hk hc hp.apart (hs.tag_big hp) (hk.tag_big hp)

end XY.Square.Facet
