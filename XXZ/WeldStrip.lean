module

public import XXZ.WeldFrame

/-!
# Turning any finite number of column transitions into an admissible trial
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

def showRow (b : α → ℕ → ℤ) (s : Rail α n) : Tape (Bar (n+1)) :=
  fun k j => if hj : j.val < n+1 then b (s ⟨j.val,hj⟩) k else 0

omit [Fintype α] in
@[simp] theorem show_at (b : α → ℕ → ℤ) (s : Rail α n) (i : Fin (n+1)) (k) :
    showRow b s k i.castSucc = b (s i) k := by simp [showRow,i.isLt]

omit [Fintype α] in
@[simp] theorem show_blank (b : α → ℕ → ℤ) (s : Rail α n) (k) :
    showRow b s k (Fin.last (n+1)) = 0 := by simp [showRow]

structure Upright (b : α → ℕ → ℤ) (h : ℕ) : Prop where
  digit : ∀ a i, b a i = 0 ∨ b a i = 1
  above : ∀ a i, h < i → b a i = 0
  hard : ∀ a i, b a i = 0 ∨ b a (i+1) = 0

namespace RailSystem

variable (p : RailSystem α I) (b : α → ℕ → ℤ) {h : ℕ}

def Excludes (p : RailSystem α I) (b : α → ℕ → ℤ) :=
  ∀ x y, p.edge x y ≠ 0 → ∀ i, b x i = 0 ∨ b y i = 0

def opening (n : ℕ) := (p.record (showRow (n := n) b)).trial

theorem fit (hb : Upright b h) (n : ℕ) : (p.opening b n).Fits h := by
  refine Ensemble.localized (p.record (showRow (n := n) b)) ?_
  intro s _ i hi
  funext k
  change showRow b s i k = 0
  induction k using Fin.lastCases with
  | last => simp
  | cast j => rw [show_at,hb.above _ i hi]

theorem legal (hb : Upright b h) (hx : p.Excludes b) (n : ℕ) :
    (p.opening b n).Legal := by
  refine Ensemble.localized (p.record (showRow (n := n) b)) ?_
  intro s hs
  change Clean (showRow b s)
  constructor
  · intro i
    refine ⟨?_,show_blank b s i,?_⟩
    · intro k
      induction k using Fin.lastCases with
      | last => simp
      | cast j => rw [show_at]; exact hb.digit _ _
    intro j k hj
    by_cases he : k.val < n+1
    · let t : Fin n := ⟨j.val,by omega⟩
      rw [show j = t.castSucc.castSucc by rfl,
        show k = t.succ.castSucc by apply Fin.ext; exact hj.symm,show_at,show_at]
      exact hx _ _ (p.supported hs t) i
    exact Or.inr (by simp [showRow,he])
  intro i k
  induction k using Fin.lastCases with
  | last => simp
  | cast j =>
    rw [show_at,show_at]
    exact hb.hard _ _

end RailSystem

namespace Bundle

variable (p : Bundle α I) (b : α → ℕ → ℤ) {h : ℕ}

def paint (b : α → ℕ → ℤ) : Color α I → ℕ → ℤ := Sum.elim b (fun _ _ => 0)

def strip (g : p.Ready) (b : α → ℕ → ℤ) (n : ℕ) :=
  (p.repaired g).opening (paint b) n

omit [Fintype α] [Fintype I] [DecidableEq I] in
theorem unpaint (hb : Upright b h) : Upright (paint (I := I) b) h := by
  constructor
  · rintro (x|z) i
    · exact hb.digit x i
    exact Or.inl rfl
  · rintro (x|z) i hi
    · exact hb.above x i hi
    rfl
  rintro (x|z) i
  · exact hb.hard x i
  exact Or.inl rfl

theorem painted (g : p.Ready) (hx : ∀ x y, p.M x y ≠ 0 → ∀ i, b x i = 0 ∨ b y i = 0) :
    (p.repaired g).Excludes (paint b) := by
  rintro (x|z) (y|t) he i
  · refine hx x y ?_ i
    intro hm
    exact he (show p.M x y * p.S = 0 by rw [hm,Matrix.zero_mul])
  · exact Or.inr rfl
  · exact Or.inl rfl
  exact Or.inl rfl

theorem use_strip (g : p.Ready) (hb : Upright b h)
    (hx : ∀ x y, p.M x y ≠ 0 → ∀ i, b x i = 0 ∨ b y i = 0) (n) :
    (p.strip g b n).Fits h ∧ (p.strip g b n).Legal :=
  ⟨(p.repaired g).fit _ (unpaint b hb) n,(p.repaired g).legal _ (unpaint b hb) (p.painted b g hx) n⟩

end Bundle

end XY.Square.Weld
