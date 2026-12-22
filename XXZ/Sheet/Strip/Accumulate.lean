module

public import XXZ.Sheet.Strip.Storage

/-!
# Exact rectangular products with optional integer weights

A left row is consumed by shifting one entry at a time. The output
remains in signed polynomial form until all contributions have been added.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes
open Gram Finset

def Represents (b n r : ℕ) (xs : List ℤ) (X : ℕ → ℕ → ℤ) : Prop :=
  xs.length = r ∧ ∀ i < r, xs[i]?.getD 0 = form b n (X i)

def scaled (p : List ℕ) (xs : List ℤ) : List ℤ :=
  List.zipWith (fun (w : ℕ) (x : ℤ) => (w:ℤ)*x) p xs

def times (w : ℕ) (xs : List ℕ) (ys : List ℤ) : List ℤ :=
  xs.map fun x => accum w (offset w) x ys

def timesEntry (w k : ℕ) (xs : List ℕ) (Y : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  ∑ t ∈ range k, val w xs i t * Y t j

def finish (b n : ℕ) (xs : List ℤ) : List ℕ :=
  let base := ((offset b : ℤ) * (spaced b n : ℤ))
  xs.map fun x => (base + x).toNat

variable {w b n m k : ℕ} {xs ys : List ℤ} {X Y : ℕ → ℕ → ℤ}

theorem Represents.extend {d : ℕ} (hw : 0 < w) (hb : w ≤ b) (hd : n ≤ 2^d)
    (x : List ℕ) :
    Represents b n x.length (Lanes.extend w b n d x) (val w x) :=
  ⟨extend_length _ _ _ _ _,fun _ hi => extend_at hw hb hd hi⟩

theorem Represents.scaled (hx : Represents b n m xs X) {p : List ℕ}
    (hp : p.length = m) :
    Represents b n m (Lanes.scaled p xs) (fun i j => (p[i]?.getD 0:ℤ) * X i j) := by
  constructor
  · simp [Lanes.scaled,hp,hx.1]
  intro i hi
  have hl : i < p.length := by omega
  have hr : i < xs.length := hx.1.symm ▸ hi
  have ht : i < (Lanes.scaled p xs).length := by simpa [Lanes.scaled,hp,hx.1] using hi
  have equ := hx.2 _ hi
  rw [List.getElem?_eq_getElem hr, Option.getD_some] at equ
  unfold Lanes.scaled at ht ⊢
  rw [List.getElem?_eq_getElem ht, Option.getD_some, List.getElem_zipWith, equ]
  simp only [List.getElem?_eq_getElem hl, Option.getD_some]
  exact (form_scale _ _ _ (X i)).symm

theorem Represents.times (hy : Represents b n k ys Y) (w : ℕ) (x : List ℕ) :
    Represents b n x.length (Lanes.times w x ys) (timesEntry w k x Y) := by
  constructor
  · simp [Lanes.times]
  intro i hi
  rw [Lanes.times, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
    Option.getD_some, accum_sum, hy.1]
  unfold timesEntry
  rw [form_sum b n _ (fun t j => val w x i t * Y t j)]
  refine sum_congr rfl fun t ht => ?_
  rw [hy.2 _ (mem_range.mp ht), form_scale b n _ (Y t), val,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem Represents.add (hx : Represents b n m xs X) (hy : Represents b n m ys Y) :
    Represents b n m (List.zipWith (·+·) xs ys) (fun i j => X i j + Y i j) := by
  constructor
  · simp [hx.1,hy.1]
  intro i hi
  have hl : i < xs.length := hx.1.symm ▸ hi
  have hr : i < ys.length := hy.1.symm ▸ hi
  have ht : i < (List.zipWith (·+·) xs ys).length := by simpa [hx.1,hy.1] using hi
  rw [List.getElem?_eq_getElem ht, Option.getD_some, List.getElem_zipWith, form_add,
    ← hx.2 _ hi, ← hy.2 _ hi, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr,
    Option.getD_some, Option.getD_some]

theorem Represents.zero (b n m : ℕ) :
    Represents b n m (List.replicate m 0) (fun _ _ => 0) := by
  refine ⟨List.length_replicate,fun i hi => ?_⟩
  simp [form, hi]

theorem Represents.finish (hx : Represents b n m xs X) (hb : 0 < b)
    (h : ∀ i < m, ∀ j < n, |X i j| < (offset b : ℤ)) {i j : ℕ}
    (hi : i < m) (hj : j < n) :
    val b (Lanes.finish b n xs) i j = X i j := by
  have hh (t : ℕ) (ht : t < n) :
      0 ≤ (offset b:ℤ) + X i t ∧ (offset b:ℤ) + X i t < 2^b := by
    have h₁ := abs_lt.mp (h i hi t ht)
    have h₂ : 2^b = 2 * (offset b:ℤ) := by
      rw [offset, Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', Nat.sub_add_cancel hb]
    omega
  have he := read (f := fun t => (offset b:ℤ) + X i t) hh hj
  rw [form_add, form_const hb] at he
  have hl : i < xs.length := hx.1.symm ▸ hi
  have hu := hx.2 _ hi
  rw [List.getElem?_eq_getElem hl, Option.getD_some] at hu
  rw [val, Lanes.finish, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some,
    Option.getD_some, hu, scalar, he]
  ring

end Strip.Lanes

end SquareBand
