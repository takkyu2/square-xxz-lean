module

public import XXZ.Sheet.Strip.Batch
public import XXZ.Sheet.Strip.Weighted

/-!
# Splitting product checks along output rows

Only the rounded output is materialized. A sequence of independent
equalities checks all the intervals. The vertical assembly lemma does
not require a literal copy of any discarded intermediate row.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Matrix Finset Gram

variable {a b c w n d s t m k l r : ℕ} {xs ys zs vs : Rows}

theorem cuts_append {x y z u : Rows} (hx : cuts b w n d s x y = true)
    (hz : cuts b w n d s z u = true) :
    cuts b w n d s (x++z) (y++u) = true := by
  have hl := cuts.length hx
  have hl' := cuts.length hz
  rw [cuts, Bool.and_eq_true, beq_iff_eq, List.length_append, List.length_append,
    hl,hl',List.zipWith_append hl,List.all_append]
  rw [cuts,Bool.and_eq_true] at hx hz
  exact ⟨rfl,Bool.and_eq_true_iff.mpr ⟨hx.2,hz.2⟩⟩

def windowTest (a c b w n d s t m : ℕ) (xs vs zs : Rows) :=
  cuts b w n d s (fast a c b n (sliceRows t m xs) vs) (sliceRows t m zs)

theorem slice_split (xs : Rows) (s m k : ℕ) :
    sliceRows s (m+k) xs = sliceRows s m xs ++ sliceRows (s+m) k xs := by
  unfold sliceRows
  rw [← List.drop_drop,← List.take_add]

theorem windowTest.join (hx : windowTest a c b w n d s t m xs vs zs = true)
    (hy : windowTest a c b w n d s (t+m) k xs vs zs = true) :
    windowTest a c b w n d s t (m+k) xs vs zs = true := by
  rw [windowTest, slice_split,slice_split zs,fast,List.map_append]
  exact cuts_append hx hy

theorem windowTest.all (hx : windowTest a c b w n d s 0 m xs vs zs = true)
    (hl : xs.length = m) (hz : zs.length = m) :
    cuts b w n d s (fast a c b n xs vs) zs = true := by
  simpa only [windowTest,sliceRows,List.drop_zero,
    List.take_of_length_le (le_of_eq hl), List.take_of_length_le (le_of_eq hz)] using hx

structure RoundedProduct (m k n a c w s : ℕ) (xs ys zs : Rows) : Prop where
  length : zs.length = m
  equal : ∀ i j, matrix m n w zs i j = (matrix m k a xs * matrix k n c ys) i j / 2^s

theorem RoundedProduct.checked (ha : 0 < a) (hc : 0 < c) (hb : c ≤ b) (hd : n ≤ 2^d)
    (hl : xs.length = m) (hr : ys.length = k)
    (hu : k * 2^a < 2^b) (hv : (k:ℤ)*((offset a:ℤ)*offset c) < offset b)
    (hw : wide c b n d ys = vs) (h₀ : 0 < w) (hs : s+w ≤ b)
    (hz : cuts b w n d s (fast a c b n xs vs) zs = true) :
    RoundedProduct m k n a c w s xs ys zs := by
  have he := fast_matrix ha hc hb hd hl hr hu hv hw rfl
  refine ⟨(cuts.length hz).symm.trans he.1,fun i j => ?_⟩
  rw [← he.2]
  exact cuts.entry h₀ hs hd hz (he.1.symm ▸ i.isLt) j.isLt

theorem RoundedProduct.exists_quotient (h : RoundedProduct m k n a c w s xs ys zs)
    (i : Fin m) (j : Fin n) :
    ∃ r : ℤ, 0 ≤ r ∧ r < 2^s ∧
      (matrix m k a xs * matrix k n c ys) i j = matrix m n w zs i j * 2^s + r := by
  rw [h.equal]
  exact ⟨_, Int.emod_nonneg _ (by positivity : (2:ℤ)^s ≠ 0),
    Int.emod_lt_of_pos _ (by positivity), (Int.ediv_mul_add_emod _ _).symm⟩

end Strip.Lanes

end SquareBand
