module

public import XXZ.ReefLoss

/-!
# A finite tower of aligned dyadic refinements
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

inductive Tower {L N : ℕ} : ℕ → Layout L N → Layout L N → Type
  | unit (p : Layout L N) : Tower 0 p p
  | next {p q r : Layout L N} {k : ℕ} (h : Split p q) (s : Tower k q r) : Tower (k+1) p r

namespace Tower

def up : {k : ℕ} → {p q : Layout L N} → Tower k p q → p.Blocks → q.Blocks
  | _,_,_,.unit _ => id
  | _,_,_,.next h s => s.up ∘ h.up

theorem at_mark (s : Tower k p q) (z : Mark L N) : s.up (loc p z) = loc q z := by
  induction s with
  | unit => rfl
  | next h s ih => rw [up,Function.comp_apply,h.up_loc,ih]

theorem close (s : Tower k p q) {x y : p.Blocks} (hx : Region.Close p x y) :
    Region.Close q (s.up x) (s.up y) := by
  induction s with
  | unit => exact hx
  | next h s ih => exact ih (h.near_up hx)

theorem adjacent (s : Tower k p q) (x : p.Blocks) (d : Dir) :
    s.up (x + arrow p d) = s.up x ∨ s.up (x + arrow p d) = s.up x + arrow q d := by
  induction s with
  | unit => exact .inr rfl
  | next h s ih =>
    rw [up,Function.comp_apply,Function.comp_apply]
    rcases up_stride h x d with he|he
    · exact .inl (congrArg _ he)
    rw [he]
    exact ih _

def append (s : Tower k p q) (h : Split q r) : Tower (k+1) p r := by
  induction s with
  | unit => exact .next h (.unit _)
  | next g _ ih => exact .next g (ih h)

omit [NeZero N] in
theorem refine_layout (hr : Sleet.Fits r n (scale B k)) :
    ∃ p, Sleet.Fits p n B ∧ Nonempty (Tower k p r) := by
  induction k generalizing r with
  | zero =>
    rw [scale_zero] at hr
    exact ⟨r,hr,⟨.unit r⟩⟩
  | succ k ih =>
    obtain ⟨q,hq,h⟩ := split_layout hr
    obtain ⟨p,hp,⟨s⟩⟩ := ih hq
    exact ⟨p,hp,⟨s.append h⟩⟩

end Tower

end XY.Square.Reef
