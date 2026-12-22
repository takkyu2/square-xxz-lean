module

public import XXZ.LoomScale

/-!
# Checking a rectangular transition by summing virtual products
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

variable (h : ∀ i : Site, p.Suitable i)
variable (f g : ℕ → Site) (E : ℕ → Rows)

def weave (n a : ℕ) (x y : ℕ) := finish (a+96) 19 (combine 19 n fun i =>
    sheet a (p.jump x (f i)) (E i) (p.jump (g i) y))

theorem weave_ok (hb : budget a) (hn : n ≤ 89)
    (hs : ∀ i : Fin n, sized (E i)) (x y : Site) :
    Packs (a+96) (d+64) (p.weave f g E n a x y)
      (∑ i : Fin n, (p.bundle h).M x (f i) * packReal d (asBlock a (E i)) *
        (p.bundle h).M (g i) y) := by
  have ht := assemble hb hn
    (fun i => sheet a (p.jump x (f i)) (E i) (p.jump (g i) y))
    (fun i => p.M x (f i) * asBlock a (E i) * p.M (g i) y) (fun i =>
      sheet_ok hb (p.sized_jump h x (f i)) (hs i) (p.sized_jump h (g i) y))
  refine ⟨ht.1,?_⟩
  simp only [p.magnify h,packReal_mul,packReal_sum]
  rw [weave,ht.2,show 32 + d + 32 = d+64 by omega]

def tab (i : ℕ) : Site := Fin.ofNat 89 i

theorem tab_eq (i : Site) : tab i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

def select (k : ℕ) (u : ℤ) (i : ℕ) := if p.flag i k == u then E i else []

def channel (a k : ℕ) (u : ℤ) := p.weave tab tab (p.select E k u) 89 a

theorem channel_ok (hb : budget a) {A : Site → RM 19}
    (hs : ∀ i : Site, Packs a d (E i) (A i)) (k : ℕ) (u : ℤ) (x y : Site) :
    Packs (a+96) (d+64) (p.channel E a k u x y)
      (projectBit (p.bundle h) p.display k u A x y) := by
  have he (i : Site) : p.flag i k = p.display i k := rfl
  have hl (i : Site) : sized (p.select E k u i) := by
    unfold select
    split
    · exact fun _ => (hs i).1
    simp [sized]
  have hw := p.weave_ok h tab tab (p.select E k u) (d:=d) hb (by decide : 89 ≤ 89) hl x y
  have hx : packReal d (0 : ZM 19) = 0 := by ext; simp [packReal,liftInt]
  rw [projectBit,letter_sum p.display k (fun z => (p.bundle h).M x z * A z *
    (p.bundle h).M z y) u]
  refine ⟨hw.1,Eq.trans ?_ hw.2⟩
  refine sum_congr rfl fun i _ => ?_
  simp only [select,tab_eq,beq_iff_eq,he i]
  split
  · rw [as_eq (hs i).1,(hs i).2]
  simp only [asBlock,↓reduceIte,hx,mul_zero,zero_mul]

end Board

end XY.Square.Weld.Loom
