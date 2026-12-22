module

public import XXZ.Sheet.Strip.Sections

/-!
# Layout of the virtual contraction

Each retained pair labels one matrix per sixteen-channel batch.
On the direct side a single batch is split into 120 short rows.
On the opposite side, 256 batches are interlaced to allow 4096
simultaneous dot products.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram Finset Matrix

def panel (a n k d t : ℕ) (xs : Rows) :=
  xs.map (trim a (n*a) k d (a*t))

def upright (a n k p i : ℕ) (xs : Slices) :=
  (turnRows (n*a) (2^p) p (xs.map fun x => x[i]?.getD 0)).take k

def tower (a n r k p : ℕ) (xs : Slices) :=
  (List.range r).map (fun i => upright a n k p i xs)

variable {n r k a d t p i j u : ℕ} {xs : Rows} {ys : Slices}

theorem panel_length (hx : xs.length = r) (a n k d t : ℕ) :
    (panel a n k d t xs).length = r := by simp [panel,hx]

theorem panel_digit (hd : k ≤ 2^d) (ht : t < n) (hj : j < k) (a x : ℕ) :
    digit a (trim a (n*a) k d (a*t) x) j = digit a x (j*n+t) := by
  have hs : a*t+a ≤ n*a := by rw [← mul_add_one,mul_comm n];exact Nat.mul_le_mul_left _ ht
  rw [trim_digit hs hd hj, ← nested ht]
  rfl

theorem panel_value (hx : xs.length = r) (hd : k ≤ 2^d) (ht : t < n)
    (hi : i < r) (hj : j < k) (a : ℕ) :
    scalar a (offset a) (sections a k (panel a n k d t xs)) (i*k+j) =
      val a xs i (j*n+t) := by
  have hl := panel_length hx a n k d t
  have hi' : i < xs.length := hx.symm ▸ hi
  rw [scalar,sections_digit (hl.symm ▸ hi) hj,panel,List.getElem?_map,
    List.getElem?_eq_getElem hi',Option.map_some,Option.getD_some,panel_digit hd ht hj,
    val,List.getElem?_eq_getElem hi',Option.getD_some,scalar]

theorem upright_length (hl : ys.length = 2^p) (hk : k ≤ 2^p) (a n i : ℕ) :
    (upright a n k p i ys).length = k := by
  rw [upright,List.length_take, turnRows_length (by simp [hl]) le_rfl,min_eq_left hk]

theorem upright_val (hl : ys.length = 2^p) (hk : k ≤ 2^p)
    (hu : u < 2^p) (hj : j < k) (ht : t < n) (a i : ℕ) :
    val a (upright a n k p i ys) j (u*n+t) = val a (ys[u]?.getD []) i (j*n+t) := by
  have hm : (ys.map fun x => x[i]?.getD 0).length = 2^p := by simp [hl]
  have hv : u < ys.length := by rwa [hl]
  have hj' : j < (upright a n k p i ys).length := by rwa [upright_length hl hk]
  rw [val, List.getElem?_eq_getElem hj',Option.getD_some,scalar]
  unfold upright at *
  have hh := turnRows_entry hm le_rfl (hj.trans_le hk) hu (n*a)
  rw [List.getElem?_eq_getElem (by rw [turnRows_length hm le_rfl];exact hj.trans_le hk),
    Option.getD_some,List.getElem?_map,List.getElem?_eq_getElem hv,Option.map_some,
    Option.getD_some] at hh
  rw [List.getElem_take, ← nested ht,hh,nested ht,val,List.getElem?_eq_getElem hv,
    Option.getD_some,scalar]

theorem tower_length (a n r k p : ℕ) (ys : Slices) :
    (tower a n r k p ys).length = r := by simp [tower]

theorem tower_width (hl : ys.length = 2^p) (hk : k ≤ 2^p) (a n r : ℕ) :
    ∀ z ∈ tower a n r k p ys, z.length = k := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  exact upright_length hl hk _ _ _

theorem tower_val (hl : ys.length = 2^p) (hk : k ≤ 2^p) (hu : u < 2^p)
    (hi : i < r) (hj : j < k) (ht : t < n) (a : ℕ) :
    val a (tower a n r k p ys).flatten (i*k+j) (u*n+t) =
      val a (ys[u]?.getD []) i (j*n+t) := by
  have he : i < (List.range r).length := by simp [hi]
  rw [stack_entry (tower_width hl hk a n r) (by rwa [tower_length]) hj,tower,
    List.getElem?_map,List.getElem?_eq_getElem he,Option.map_some,Option.getD_some,
    List.getElem_range, upright_val hl hk hu hj ht]

end Strip.Lanes

end SquareBand
