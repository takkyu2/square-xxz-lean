module

public import XXZ.LoomCounter

/-!
# Assembling the mass and weighted population of the strip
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

variable (u v : ℕ → ℤ)

def Portion (l m : ℕ) := ∀ i, l ≤ i → i < m → p.Read i (u i) (v i)

variable {p u v}

theorem Portion.one {i : ℕ} (h : p.Read i (u i) (v i)) : p.Portion u v i (i+1) := by
  intro j hj ht
  rwa [show j = i by omega]

theorem Portion.join {l m n : ℕ} (ha : p.Portion u v l m) (hb : p.Portion u v m n) :
    p.Portion u v l n := by
  intro j hj ht
  rcases lt_or_ge j m with h|h
  · exact ha j hj h
  exact hb j h ht

def tallied (p : Board) (u v : ℕ → ℤ) :=
  let a := addUp 89 u
  let d := addUp 89 v
  let q := addUp 89 fun i => u i * p.freq i
  decide (0 < d ∧ (a*2^64+d)*100000000 ≤ 100000006*2^166 ∧
    191625787*2^103 ≤ q*100000000)

namespace Portion
variable (t : p.Portion u v 0 89)
include t

theorem accepted (i : Site) : p.Suitable i := (t i (Nat.zero_le _) i.isLt).right

theorem exclusion : (p.bundle t.accepted).Allowed p.display 8 :=
  p.permitted t.accepted (fun i => (t i (Nat.zero_le _) i.isLt).legal)

theorem total_m :
    (p.bundle t.accepted).m = ((2:ℝ)^166)⁻¹ * addUp 89 v := by
  rw [Bundle.m,addUp_eq,Int.cast_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [value_mass,(t i (Nat.zero_le _) i.isLt).loss]

theorem total_Z :
    (p.bundle t.accepted).Z =
      ((2:ℝ)^102)⁻¹ * addUp 89 u + ((2:ℝ)^166)⁻¹ * addUp 89 v := by
  rw [Bundle.Z,t.total_m,addUp_eq 89 u,Int.cast_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [value_node,(t i (Nat.zero_le _) i.isLt).node]

theorem total_pop :
    (p.bundle t.accepted).population p.display 8 =
      ((2:ℝ)^103)⁻¹ * addUp 89 (fun i => u i * p.freq i) := by
  rw [population_eq,addUp_eq,Int.cast_sum,mul_sum,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [value_node,(t i (Nat.zero_le _) i.isLt).node,Int.cast_mul]
  ring

theorem statistics (ht : p.tallied u v) :
    (p.bundle t.accepted).Ready ∧ (p.bundle t.accepted).Z ≤ 1.00000006 ∧
    1.91625787 ≤ (p.bundle t.accepted).population p.display 8 := by
  obtain ⟨hm,hz,hq⟩ := of_decide_eq_true ht
  refine ⟨⟨fun i => ?_,?_⟩,?_,?_⟩
  · rw [value_D]
    exact ((t i (Nat.zero_le _) i.isLt).defect t.accepted i.isLt).smul (by positivity)
  · rw [t.total_m]
    positivity
  · rw [t.total_Z]
    have hh := Int.cast_le (R:=ℝ) |>.mpr hz
    push_cast at hh
    linarith only [hh]
  · rw [t.total_pop]
    have hh := Int.cast_le (R:=ℝ) |>.mpr hq
    push_cast at hh
    linarith only [hh]

end Portion

end Board

end XY.Square.Weld.Loom
