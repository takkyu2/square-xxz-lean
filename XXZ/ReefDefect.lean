module

public import XXZ.ReefFaces

/-!
# An error field that vanishes across the outside boundary
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Reef

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable (A : p.Blocks → Prop) (f g : p.Blocks → α)

def Regular (p : Layout L N) (A : p.Blocks → Prop) (f g : p.Blocks → α) :=
  ∀ i j, A i → ¬A j → Region.Close p i j → f i = g i

def defect (m : α → ℝ) (i : p.Blocks) :=
  if A i then m (f i) - m (g i) else 0

theorem neighbor (p : Layout L N) (d : Dir) (i : p.Blocks) :
    Region.Close p i (i+arrow p d) := by
  rcases d with _|(_|_) <;> simp [Region.Close,Region.near,arrow]

theorem at_edge (h : Regular p A f g) (m : α → ℝ) (d : Dir) (i : p.Blocks) :
    diff (Brook.jump p (defect A f g m) d i) ≤ gradient p A f d i + gradient p A g d i := by
  have hn := neighbor p d i
  by_cases hx : Brook.jump p (defect A f g m) d i
  · have hi : A i := by
      by_contra hb
      apply hx
      by_cases hj : A (i+arrow p d)
      · simp [defect,hb,hj,h _ _ hj hb hn.swap]
      simp [defect,hb,hj]
    have hj : A (i+arrow p d) := by
      by_contra hb
      exact hx (by simp [defect,hi,hb,h _ _ hi hb hn])
    rw [diff,ite_eq_left hx]
    rcases eq_or_ne (f i) (f (i+arrow p d)) with he|he
    · have hg : g i ≠ g (i+arrow p d) := fun h' => hx (by simp [defect,hi,hj,he,h'])
      simp only [gradient,edge,diff,ite_eq_left (show Cross A g i (i+arrow p d) from ⟨hi,hj,hg⟩)]
      omega
    simp only [gradient,edge,diff,ite_eq_left (show Cross A f i (i+arrow p d) from ⟨hi,hj,he⟩)]
    omega
  rw [diff,ite_eq_right hx]
  exact Nat.zero_le _

end XY.Square.Reef
