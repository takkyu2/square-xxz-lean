module

public import XXZ.Sheet.Strip.Triangle

/-!
# Disjoint row certificates for a weighted Gram matrix

The final transpose can be replaced by a global sign once parity has
been proved. Row intervals are measured from the top of the full matrix.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Matrix Finset Gram

def sliceRows (s k : ℕ) (q : List ℕ) := (q.drop s).take k

def weightedPart (a b n d s k : ℕ) (p q : List ℕ) : List ℕ :=
  finish b n (times a (sliceRows s k q) (scaled p (extend a b n d q)))

def coordinate (p : List ℕ) (i : ℕ) : ℕ := p[i]?.getD 0

def weightTest (D : ℕ) (p : List ℕ) : Bool := p.all (fun x => 0 < x && x ≤ D)

def gramW (n a : ℕ) (p q : List ℕ) :=
  let C := matrix n n a q
  C * weights n p * Cᵀ

variable {a b n d s k D : ℕ} {p q y : List ℕ}

theorem slice_length (hl : q.length = n) (hs : s+k ≤ n) :
    (sliceRows s k q).length = k := by
  rw [sliceRows,List.length_take,List.length_drop,hl,min_eq_left (by omega)]

theorem slice_val (hl : q.length = n) (hs : s+k ≤ n) {i : ℕ} (hi : i < k) (w j : ℕ) :
    val w (sliceRows s k q) i j = val w q (s+i) j := by
  have h₁ : i < (sliceRows s k q).length := by rwa [slice_length hl hs]
  have h₂ : s+i < q.length := by omega
  rw [val,val,List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,Option.getD_some,
    Option.getD_some]
  unfold sliceRows at *
  rw [List.getElem_take,List.getElem_drop]

theorem weightTest.entry (hp : p.length = n) (ht : weightTest D p = true) (i : Fin n) :
    0 < coordinate p i ∧ coordinate p i ≤ D := by
  have hi : i.val < p.length := by rw [hp]; exact i.isLt
  rw [coordinate,List.getElem?_eq_getElem hi, Option.getD_some]
  simpa using List.all_eq_true.mp ht p[i.val] (List.getElem_mem _)

theorem weightedPart_eq (ha : 0 < a) (hb : a ≤ b) (hd : n ≤ 2^d)
    (hp : p.length = n) (ht : weightTest D p = true) (hq : q.length = n) (hs : s+k ≤ n)
    (hc : (n:ℤ) * ((offset a:ℤ) * (D * offset a)) < offset b)
    (hy : weightedPart a b n d s k p q = y) :
    y.length = k ∧
    matrix k n b y = matrix k n a (sliceRows s k q) * (weights n p * matrix n n a q) := by
  have he := ((Encodes.extend ha hb hd hq).scaled hp).times (slice_length hq hs) a
  subst y
  refine ⟨finish_length he,he.finish (ha.trans_le hb) (fun i j =>
    lt_of_le_of_lt (cap_product (matrix_bound ha _) ?_ i j) hc)⟩
  intro i j
  rw [weights,diagonal_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ (p[i.val]?.getD 0:ℤ))]
  exact mul_le_mul (by exact_mod_cast (weightTest.entry hp ht i).2) (matrix_bound ha _ _ _)
    (abs_nonneg _) (by positivity)

theorem weightedPart_entry {neg : Bool}
    (ha : 0 < a) (hb : a ≤ b) (hd : n ≤ 2^d)
    (hp : p.length = n) (ht : weightTest D p = true) (hq : q.length = n) (hs : s+k ≤ n)
    (hc : (n:ℤ) * ((offset a:ℤ) * (D * offset a)) < offset b)
    (hqt : (matrix n n a q)ᵀ = parity neg • matrix n n a q)
    (hy : weightedPart a b n d s k p q = y)
    (i : Fin k) (j : Fin n) :
    parity neg * val b y i j = gramW n a p q ⟨s+i.val,by omega⟩ j := by
  change parity neg * matrix k n b y i j = _
  rw [(weightedPart_eq ha hb hd hp ht hq hs hc hy).2]
  simp only [gramW,hqt,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc]
  congr 1
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun t _ => ?_
  exact congrArg (· * _) (slice_val hq hs i.isLt a t)

end Strip.Lanes

end SquareBand
