module

public import XXZ.FilmSides
public import XXZ.Sheet.Strip.Grid

/-!
# Packed matrix of all left and right virtual contractions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer
open SquareBand.Strip.Lanes

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}


def direct (r n : ℕ) (p : Rows) :=
  (List.range n).map fun i => sections 96 r (panel 96 n r 5 i p)

def indirect (r m : ℕ) (q : Rows) :=
  (q.map fun x => splitRows 96 r m x).flatten

def contract (r n m : ℕ) (p q : Rows) :=
  product 96 96 208 m 6 (direct r n p) (indirect r m q)

theorem direct_entry (hp : p.length = r) (hr : r ≤ 32) (x : Fin n) (i j : Fin r) :
    matrix n (r*r) 96 (direct r n p) x (address i j) = plane r n 96 p x i j := by
  have hi : x.val < (List.range n).length := by simp
  simp only [matrix,Matrix.of_apply,Strip.Lanes.val,direct,List.getElem?_map,
    List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,List.getElem_range]
  exact panel_value hp (show r ≤ 2^5 by omega) x.isLt i.isLt j.isLt 96

theorem indirect_length (hq : q.length = r) (m : ℕ) : (indirect r m q).length = r*r := by
  have h : ∀ y ∈ q.map (fun x => splitRows 96 r m x), y.length = r := by simp
  rw [indirect,stack_length h,List.length_map,hq]

theorem indirect_entry (hq : q.length = r) (y : Fin m) (i j : Fin r) :
    matrix (r*r) m 96 (indirect r m q) (address i j) y = plane r m 96 q y i j := by
  have h : ∀ u ∈ q.map (fun x => splitRows 96 r m x), u.length = r := by simp
  have hi : i.val < q.length := hq.symm ▸ i.isLt
  have ht := stack_entry h (show i.val < (q.map (fun x => splitRows 96 r m x)).length by
    rw [List.length_map]; exact hi) j.isLt 96 y.val
  rw [List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,
    split_at j.isLt y.isLt] at ht
  simpa only [matrix,Matrix.of_apply,plane,Strip.Lanes.val,indirect,address,
    List.getElem?_eq_getElem hi,Option.getD_some] using ht

theorem contract_eq (hr : r ≤ 32) (hm : m ≤ 64) (_hp : p.length = r) (hq : q.length = r) :
    matrix n m 208 (contract r n m p q) =
      matrix n (r*r) 96 (direct r n p) * matrix (r*r) m 96 (indirect r m q) := by
  have hh := Nat.mul_le_mul hr hr
  have hb : (↑(r*r:ℕ):ℤ) ≤ 1024 := by omega
  exact (fast_matrix (by decide : 0 < 96) (by decide : 0 < 96) (by decide : 96 ≤ 208)
    (show m ≤ 2^6 from hm) (by simp [direct] : (direct r n p).length = n) (indirect_length hq m)
    (by omega) (by norm_num [offset]; omega) rfl rfl).2

theorem contract_read (hr : r ≤ 32) (hm : m ≤ 64) (hp : p.length = r) (hq : q.length = r)
    (x : Fin n) (y : Fin m) :
    Strip.Transfer.inner (environment r n p x) (environment r m q y) =
      (matrix n m 208 (contract r n m p q) x y : ℝ) / 2^168 := by
  rw [inner_eq,contract_eq hr hm hp hq,Matrix.mul_apply,
    ← Equiv.sum_comp (finProdFinEquiv (m:=r) (n:=r)),Fintype.sum_prod_type]
  simp only [Int.cast_sum,sum_div]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he : finProdFinEquiv (i,j) = address i j := by
    apply Fin.ext
    change j.val+r*i.val=i.val*r+j.val
    ring
  rw [he,direct_entry hp hr,indirect_entry hq]
  simp only [environment,Matrix.smul_apply,Strip.overReal,Matrix.of_apply,smul_eq_mul,Int.cast_mul]
  ring

end SquareBand.Film
