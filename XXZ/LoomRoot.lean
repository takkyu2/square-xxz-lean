module

public import XXZ.LoomAlphabet

/-!
# First exposed column on either side of an inward hop
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

set_option exponentiation.threshold 1024

abbrev Roots := Small → Small → High → Rows
abbrev Forks := Tail → Tail → High → Rows
abbrev Leaves := Branch → Branch → High → Rows

def roots (k : ℕ) (u : ℤ) (f : Chart) (i j : Small) (r : High) :=
  p.walk (Sum.inl ∘ tab) (Sum.inl ∘ tab) (p.select p.left k u) 89 50 (f i r) (f j r)

variable (h : ∀ i : Site, p.Suitable i)

theorem root_read (u : ℤ) (f : Chart) (i j : Small) (r : High) :
    Packs 146 115 (p.roots k u f i j r) (firstBranch (p.bundle h) p.display k f u i j r) := by
  have he (z : Site) : p.flag z k = p.display z k := rfl
  have hl (z : Site) : sized (p.select p.left k u z) := by
    unfold select
    split
    · exact fun _ => (p.packed_L h z).1
    simp [sized]
  have hw := p.walk_ok h (Sum.inl ∘ tab) (Sum.inl ∘ tab) (p.select p.left k u)
    (d:=51) (by decide : budget 50) (by decide : 89 ≤ 89) hl (f i r) (f j r)
  have hx : packReal 51 (0 : ZM 19) = 0 := by ext; simp [packReal,liftInt]
  rw [firstBranch,letter_sum p.display k (fun z =>
    arm ((p.bundle h).extend (Fin 512)) (.inl z) (f i r) (f j r)) u]
  refine ⟨hw.1,Eq.trans ?_ hw.2⟩
  refine sum_congr rfl fun z _ => ?_
  simp only [select,tab_eq,beq_iff_eq,he z,Function.comp_apply]
  split
  · rw [as_eq (p.packed_L h z).1,← (p.packed_L h z).2]; rfl
  simp only [asBlock,↓reduceIte,hx,mul_zero,zero_mul]

def Rooted (k : ℕ) (u : ℤ) (f : Chart) (R : Roots) (i j : Small) (r : High) :=
  Packs 146 115 (R i j r) (dress (p.large h)
    (firstBranch (p.bundle h) p.display k f u i j r))

theorem root_checked {u : ℤ} {f : Chart} {R : Roots} {i j : Small} {r : High}
    (he : both 146 (p.roots k u f i j r) (R i j r)) : p.Rooted h k u f R i j r := by
  exact p.both_packs h (p.root_read h u f i j r) he

end Board

end XY.Square.Weld.Loom
