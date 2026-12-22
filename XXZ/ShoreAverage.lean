module

public import XXZ.ShoreConstant

/-!
# Transferring a uniform component fraction up an arbitrary tower
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shore

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

theorem children_average (h : Split p q) (u : Story L N) (l : Component u) (x : q.Blocks) :
    Facet.fraction (q.assignment u x) l =
      uniform (fun b : Bit => Facet.fraction (p.assignment u (h.down x b)) l) := by
  unfold Facet.fraction
  rw [share_eq,via h.embed]
  simp only [Layout.assignment,h.pos,share_eq]
  apply congrArg uniform
  funext b
  apply congrArg uniform
  funext j
  split <;> rfl

theorem transfer (s : Tower k p q) (u : Story L N) (l : Component u) (x : q.Blocks)
    (h : ∀ i, s.up i = x → c ≤ Facet.fraction (p.assignment u i) l) :
    c ≤ Facet.fraction (q.assignment u x) l := by
  induction s with
  | unit => exact h x rfl
  | @next p q r k e t ih =>
    apply ih
    intro i hi
    rw [children_average e]
    refine (uniform_const (D:=Bit) c).symm.trans_le (uniform_le (fun b => h _ ?_))
    rw [Tower.up,Function.comp_apply,e.up_down,hi]

def join (s : Tower k p q) (a : Tower j q r) : Tower (j+k) p r := by
  induction s with
  | unit => exact a
  | next h _ ih => exact .next h (ih a)

theorem join_up (s : Tower k p q) (a : Tower j q r) (i : p.Blocks) :
    (join s a).up i = a.up (s.up i) := by
  induction s with
  | unit => rfl
  | next h t ih => exact ih a (h.up i)

end XY.Square.Shore
