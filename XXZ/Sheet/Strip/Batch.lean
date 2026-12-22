module

public import XXZ.Sheet.Strip.Floor

/-!
# Row products and square batches

A batch has one row per left virtual index. Each word in the row contains
a fixed number of consecutive entries, indexed by the batch label. A
transpose of these words preserves the label.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Matrix Finset Gram

abbrev Rows := List ℕ

variable {a b c m n k r d l s : ℕ} {xs ys zs vs : Rows}

def product (a c b n d : ℕ) (xs ys : Rows) :=
  fast a c b n xs (wide c b n d ys)

theorem fast_matrix (ha : 0 < a) (hc : 0 < c) (hb : c ≤ b) (hd : n ≤ 2^d)
    (hl : xs.length = m) (hr : ys.length = k)
    (hu : k * 2^a < 2^b) (hv : (k:ℤ)*((offset a:ℤ)*offset c) < offset b)
    (hw : wide c b n d ys = vs) (he : fast a c b n xs vs = zs) :
    zs.length = m ∧ matrix m n b zs = matrix m k a xs * matrix k n c ys := by
  subst zs vs
  rw [fast_eq (by rwa [hr])]
  have h := (Encodes.extend hc hb hd hr).times hl a
  exact ⟨finish_length h, h.finish (hc.trans_le hb) (fun i j =>
    (cap_product (matrix_bound ha _) (matrix_bound hc _) i j).trans_lt hv)⟩

def plane (r n w : ℕ) (xs : Rows) (t : Fin n) : Rect r r :=
  Matrix.of fun i j => val w xs i (j.val*n+t.val)

def address (j : Fin r) (t : Fin n) : Fin (r*n) :=
  ⟨j.val*n+t.val,lane_bound j.isLt t.isLt⟩

theorem plane_eq (r n w : ℕ) (xs : Rows) (t : Fin n) (i j : Fin r) :
    plane r n w xs t i j = matrix r (r*n) w xs i (address j t) := rfl

theorem plane_turn (w : ℕ) (hl : xs.length = r) (hd : r ≤ 2^d) (t : Fin n) :
    plane r n w (turnRows (n*w) r d xs) t = (plane r n w xs t)ᵀ := by
  ext i j
  simp only [plane, Matrix.of_apply, Matrix.transpose_apply, val, scalar]
  rw [← nested t.isLt,turnRows_entry hl hd i.isLt j.isLt,nested t.isLt]

theorem plane_product (ha : 0 < a) (hc : 0 < c) (hb : c ≤ b) (hd : r*n ≤ 2^d)
    (hl : xs.length = r) (hr : ys.length = r)
    (hu : r * 2^a < 2^b) (hv : (r:ℤ)*((offset a:ℤ)*offset c) < offset b)
    (hw : wide c b (r*n) d ys = vs) (he : fast a c b (r*n) xs vs = zs) (t : Fin n) :
    plane r n b zs t = matrix r r a xs * plane r n c ys t := by
  have h := fast_matrix ha hc hb hd hl hr hu hv hw he
  ext i j
  rw [plane_eq,h.2,Matrix.mul_apply,Matrix.mul_apply]
  exact sum_congr rfl fun _ _ => rfl

def cuts (b w n d s : ℕ) (xs ys : Rows) : Bool :=
  xs.length == ys.length && (List.zipWith (floorTest b w n d s) xs ys).all id

def shorten (b w n d s : ℕ) (xs : Rows) := xs.map (floorWord b w n d s)

theorem cuts.length (h : cuts b a n d s xs ys = true) : xs.length = ys.length :=
  by rw [cuts,Bool.and_eq_true,beq_iff_eq] at h; exact h.1

theorem cuts.entry (hw : 0 < a) (hs : s+a ≤ b) (hd : n ≤ 2^d)
    (h : cuts b a n d s xs ys = true) {i j : ℕ} (hi : i < xs.length) (hj : j < n) :
    val a ys i j = val b xs i j / 2^s := by
  have hi' : i < ys.length := by rwa [← cuts.length h]
  have ht : i < (List.zipWith (floorTest b a n d s) xs ys).length := by
    rw [List.length_zipWith];exact lt_min hi hi'
  rw [cuts, Bool.and_eq_true] at h
  have he := List.all_eq_true.mp h.2 _ (List.getElem_mem ht)
  rw [id_eq,List.getElem_zipWith] at he
  rw [val, val, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi, Option.getD_some,
    Option.getD_some]
  exact floorTest.entry hw hs hd he hj

theorem cuts.plane (hw : 0 < a) (hs : s+a ≤ b) (hd : r*n ≤ 2^d)
    (h : cuts b a (r*n) d s xs ys = true) (hl : xs.length = r) (t : Fin n) (i j : Fin r) :
    Lanes.plane r n a ys t i j = Lanes.plane r n b xs t i j / 2^s :=
  cuts.entry hw hs hd h (hl.symm ▸ i.isLt) (address j t).isLt

end Strip.Lanes

end SquareBand
