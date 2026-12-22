module

public import XXZ.CanalToggle

/-!
# The component budget at cuts and free time faces
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Canal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}

variable (D : Fin N → Gate L) (u : Story L N)

def here (i : Fin N) (l : Letter L) : Finset (Component u) :=
  match l with
  | none => ∅
  | some m => if m ∈ (D i).cut then {node u i m.1.1,node u (i+1) m.1.1} else ∅

def affected : Finset (Component u) :=
  univ.biUnion fun i => here D u i (u i) ∪ (D i).slots.image (node u (i+1))

theorem affected_le : (affected D u).card ≤ budget D u := by
  refine card_biUnion_le.trans (sum_le_sum fun i _ =>
    (card_union_le ..).trans (Nat.add_le_add ?_ card_image_le))
  cases u i with
  | none => exact le_rfl
  | some m =>
    by_cases hm : m ∈ (D i).cut
    · simp only [bits,here,hm,ite_true]
      exact (card_insert_le ..).trans (by simp)
    simp [here,bits,hm]

def Stops (φ : Film L N) :=
  (∀ i x, x ∈ (D i).slots → φ (i+1) x = false) ∧
    (∀ i m, u i = some m → m ∈ (D i).cut → ∀ x, incident m.1 x →
      φ i x = false ∧ φ (i+1) x = false)

theorem stopped (r : Component u → Bool) (h : ∀ j ∈ affected D u, r j = false) :
    Stops D u (color u r) := by
  constructor
  · intro i x hx
    exact h _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ (mem_image_of_mem _ hx)⟩)
  rintro i ⟨e,b⟩ hi hh x hx
  have g := valid_color u r i
  rw [hi] at g
  have ha : color u r i e.1 = false ∧ color u r (i+1) e.1 = false := by
    constructor <;> apply h <;> refine mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ ?_⟩ <;>
      simp [hi,here,hh]
  rcases hx with rfl|rfl
  · exact ha
  exact ⟨g.1.symm.trans ha.1,g.2.1.symm.trans ha.2⟩

end XY.Square.Canal
