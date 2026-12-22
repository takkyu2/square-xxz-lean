module

public import XXZ.TetherWords

/-!
# Bounds by arbitrary words of bounded length
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tether

open Finset Matrix Perron SwapTail

variable {L n m k : ℕ} {l r u : SwapTail.Test (Site L)} {p q : Perm (Site L)}
  {e : Edge L} {a b c s t x y h K μ ε δ γ : ℝ} {C : ℕ → ℝ}
variable {i j v w : Site L} {σ τ : Config (Site L)} {z : Parameters}
variable {A B D E F G : Rop L}

def Budget (l r : SwapTail.Test (Site L)) (n : ℕ) (a : ℝ) :=
  ∀ d : Word (Site L), d.length ≤ n → avg l r (word d) ≤ a

structure Size (A : Rop L) (n : ℕ) (a : ℝ) : Prop where
  cost : 0 ≤ a
  nn : NN A
  bound : ∀ {l r : SwapTail.Test (Site L)} {b : ℝ}, 0 ≤ l → 0 ≤ r → Budget l r n b → avg l r A ≤ a*b

theorem Budget.pos (h : Budget l r n b) (hl : 0 ≤ l) (hr : 0 ≤ r) : 0 ≤ b :=
  (pos_products hl (col_nn (word_nn []) hr)).trans (h [] (Nat.zero_le _))

theorem Budget.mono (h : Budget l r n b) (hm : m ≤ n) : Budget l r m b :=
  fun d hd => h d (hd.trans hm)

theorem Size.mono (h : Size A n a) (hm : n ≤ m) (hx : a ≤ x) : Size A m x :=
  ⟨h.cost.trans hx,h.nn,fun hl hr hh => (h.bound hl hr (hh.mono hm)).trans
    (mul_le_mul_of_nonneg_right hx (hh.pos hl hr))⟩

theorem size_word (d : Word (Site L)) : Size (word d) d.length 1 :=
  ⟨zero_le_one,word_nn d,fun _ _ h => by rw [one_mul]; exact h d le_rfl⟩

theorem size_eye (L : ℕ) : Size (1 : Rop L) 0 1 := by
  simpa [word] using size_word ([] : Word (Site L))

theorem size_atom (i : Site L) (b : Bool) : Size (atom i b) 1 1 := by
  simpa [word] using size_word [(i,b)]

theorem size_pair (i j : Site L) : Size (pair i j) 2 1 := by
  simpa [word,pair] using size_word [(i,true),(j,false)]

theorem avg_add (l r : SwapTail.Test (Site L)) (A B : Rop L) :
    avg l r (A+B) = avg l r A + avg l r B := by rw [avg,add_mulVec,dotProduct_add]; rfl

theorem avg_scale (l r : SwapTail.Test (Site L)) (a : ℝ) (A : Rop L) :
    avg l r (a • A) = a * avg l r A := by rw [avg,smul_mulVec,dotProduct_smul]; rfl

theorem Size.add (h : Size A n a) (g : Size B n b) : Size (A+B) n (a+b) := by
  refine ⟨add_nonneg h.cost g.cost,fun i j => add_nonneg (h.nn i j) (g.nn i j),?_⟩
  intro l r c hl hr hh
  rw [avg_add,add_mul]
  exact add_le_add (h.bound hl hr hh) (g.bound hl hr hh)

theorem Size.smul (h : Size A n a) (hb : 0 ≤ b) : Size (b • A) n (b*a) := by
  refine ⟨mul_nonneg hb h.cost,fun i j => mul_nonneg hb (h.nn i j),?_⟩
  intro l r c hl hr hh
  rw [avg_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.bound hl hr hh) hb

theorem Size.mul (h : Size A n a) (g : Size B m b) : Size (A*B) (n+m) (a*b) := by
  refine ⟨mul_nonneg h.cost g.cost,times_nn h.nn g.nn,?_⟩
  intro l r c hl hr hh
  rw [avg,← mulVec_mulVec,mul_assoc]
  refine h.bound hl (col_nn g.nn hr) ?_
  intro d hd
  rw [avg,dotProduct_mulVec]
  refine g.bound (row_nn (word_nn d) hl) hr ?_
  intro f hf
  rw [avg,← dotProduct_mulVec,mulVec_mulVec,← word_cat]
  exact hh _ (by rw [List.length_append]; exact Nat.add_le_add hd hf)

theorem Size.below (h : Size A n a) (hb : NN B) (he : Below B A) : Size B n a :=
  ⟨h.cost,hb,fun hl hr hh => (dot_incr hl (op_le he hr)).trans (h.bound hl hr hh)⟩

end XY.Square.Tether
