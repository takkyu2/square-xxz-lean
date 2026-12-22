module

public import XXZ.FilmPermute

/-!
# Integer evaluation against both projected auxiliary operators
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


set_option exponentiation.threshold 1024

def install (m : ℕ) (x c : Rows) :=
  product 128 52 192 m 7 (product 52 58 128 m 7 x c) (swap 52 m 7 7 x)

def values (m : ℕ) (zs x c : Rows) :=
  product 208 192 416 m 7 zs (swap 192 m 7 7 (install m x c))

def addTrace (m : ℕ) (zs : Rows) :=
  ((List.range m).map fun i => Strip.Lanes.val 416 zs i i).sum

def charge (m : ℕ) (zs x c : Rows) : ℤ :=
  addTrace m (values m zs x c)

theorem addTrace_eq (m : ℕ) (zs : Rows) :
    addTrace m zs = (matrix m m 416 zs).trace := by
  change _ = ∑ i : Fin m, Strip.Lanes.val 416 zs i i
  rw [Fin.sum_univ_eq_sum_range (fun i => Strip.Lanes.val 416 zs i i) m]
  unfold addTrace
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ,List.map_append,List.sum_append,ih,sum_range_succ]; simp

variable {x c zs : Rows}

theorem install_eq (hm : m ≤ 128) (hx : x.length = m) (hc : c.length = m) :
    (install m x c).length = m ∧ matrix m m 192 (install m x c) =
      matrix m m 52 x * matrix m m 58 c * (matrix m m 52 x)ᵀ := by
  have hh : (m : ℤ) ≤ 128 := by omega
  have hp := fast_matrix (by decide : 0 < 52) (by decide : 0 < 58) (by decide : 58 ≤ 128)
    (show m ≤ 2^7 from hm) hx hc (by omega) (by norm_num [offset]; omega) rfl rfl
  have hq := fast_matrix (by decide : 0 < 128) (by decide : 0 < 52) (by decide : 52 ≤ 192)
    (show m ≤ 2^7 from hm) hp.1 (swap_length 52 m 7 7 x)
    (by omega) (by norm_num [offset]; omega) rfl rfl
  rw [hp.2,swap_matrix (by decide) (show m ≤ 2^7 from hm) (show m ≤ 2^7 from hm) hx] at hq
  exact hq

theorem charge_eq (hm : m ≤ 128) (hz : zs.length = m) (hx : x.length = m)
    (hc : c.length = m) :
    charge m zs x c = (matrix m m 208 zs * (matrix m m 52 x * matrix m m 58 c *
      (matrix m m 52 x)ᵀ)ᵀ).trace := by
  have hh : (m : ℤ) ≤ 128 := by omega
  have hp := fast_matrix (by decide : 0 < 208) (by decide : 0 < 192) (by decide : 192 ≤ 416)
    (show m ≤ 2^7 from hm) hz (swap_length 192 m 7 7 (install m x c))
    (by omega) (by norm_num [offset]; omega) rfl rfl
  obtain ⟨hl,he⟩ := install_eq hm hx hc
  rw [swap_matrix (by decide) (show m ≤ 2^7 from hm) (show m ≤ 2^7 from hm) hl,he] at hp
  rw [charge,addTrace_eq]
  exact congrArg Matrix.trace hp.2

end SquareBand.Film
