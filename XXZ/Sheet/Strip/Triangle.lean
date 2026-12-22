module

public import XXZ.Sheet.Strip.Contraction

/-!
# Boundary matrices with prescribed transpose parity

Only one triangular array is needed. The operator is obtained by adding
or subtracting its transpose. No symmetry of the input is assumed.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram Matrix Finset

def parity (neg : Bool) : ℤ := if neg then -1 else 1

def pad (w n : ℕ) (t : List ℕ) : List ℕ :=
  (List.range n).map fun j =>
    t[j]?.getD 0 + (offset w * (spaced w n - spaced w (j+1)))

def blend (neg : Bool) (u v : List ℤ) :=
  List.zipWith (fun x y => x + parity neg * y) u v

def reflect (w b n d : ℕ) (neg : Bool) (t : List ℕ) :=
  let u := pad w n t
  finish b n (blend neg (extend w b n d u) (extend w b n d (swap w n d d u)))

variable {w b n d k S : ℕ} {neg : Bool} {t q : List ℕ}

@[simp] theorem pad_length (w n : ℕ) (t : List ℕ) : (pad w n t).length = n := by simp [pad]

theorem Encodes.blend {xs ys : List ℤ} {X Y : Rect k n}
    (hx : Encodes b xs X) (hy : Encodes b ys Y) (neg : Bool) :
    Encodes b (Lanes.blend neg xs ys) (X + parity neg • Y) := by
  obtain ⟨f,hf,he⟩ := hx
  obtain ⟨g,hg,hh⟩ := hy
  refine ⟨fun i j => f i j + parity neg * g i j, ⟨?_,?_⟩, fun i j => ?_⟩
  · simp [Lanes.blend,hf.1,hg.1]
  · intro i hi
    have hl : i < xs.length := hf.1.symm ▸ hi
    have hr : i < ys.length := hg.1.symm ▸ hi
    have ht : i < (Lanes.blend neg xs ys).length := by
      simpa [Lanes.blend, hf.1,hg.1] using hi
    unfold Lanes.blend at ht ⊢
    rw [List.getElem?_eq_getElem ht, Option.getD_some, form_add,
      form_scale b n (parity neg) (g i), ← hf.2 _ hi, ← hg.2 _ hi,
      List.getElem_zipWith, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr,
      Option.getD_some, Option.getD_some]
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, he i j, hh i j]

theorem reflect_formula (hw : 0 < w) (hb : w ≤ b) (hd : n ≤ 2^d)
    (hc : 2 * (offset w : ℤ) < offset b)
    (hq : reflect w b n d neg t = q) : q.length = n ∧
    let T := matrix n n w (pad w n t)
    matrix n n b q = T + parity neg • Tᵀ := by
  let u := pad w n t
  have he := (Encodes.extend hw hb hd (pad_length w n t)).blend
    (Encodes.extend hw hb hd (swap_length w n d d u)) neg
  rw [swap_matrix hw hd hd (pad_length w n t)] at he
  subst q
  refine ⟨finish_length he, he.finish (hw.trans_le hb) ?_⟩
  intro i j
  rw [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.transpose_apply]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,show |parity neg| = 1 by cases neg <;> norm_num [parity],one_mul]
  exact lt_of_le_of_lt (add_le_add (matrix_bound hw _ i j) (matrix_bound hw _ j i))
    (by rwa [← two_mul])

theorem reflect_parity (hw : 0 < w) (hb : w ≤ b) (hd : n ≤ 2^d)
    (hc : 2 * (offset w : ℤ) < offset b)
    (hq : reflect w b n d neg t = q) :
    q.length = n ∧ (matrix n n b q)ᵀ = parity neg • matrix n n b q := by
  obtain ⟨hl,he⟩ := reflect_formula hw hb hd hc hq
  refine ⟨hl,?_⟩
  rw [he]
  cases neg <;> simp [parity, add_comm]

theorem realRect_parity (S : ℕ) (hq : (matrix n n b q)ᵀ = parity neg • matrix n n b q) :
    (realRect n n b S q)ᴴ = realRect n n b S q ∨
    (realRect n n b S q)ᴴ = -realRect n n b S q := by
  rw [realRect,conjTranspose_smul,star_trivial,← liftInt_transpose,hq]
  cases neg
  · left; simp [parity]
  · right; ext i j; simp [parity,liftInt]

end Strip.Lanes

end SquareBand
