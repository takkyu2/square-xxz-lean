module

public import XXZ.Sheet.Strip.RealPass

/-!
# Stability of a sequence of transfers on the left and right

The test bound for a left environment is dual to the bound for a right
environment. A subalphabet inherits the capacity of a whole column.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Transfer

open Matrix Finset Lanes

variable {d f g : Type} [Fintype d] [Fintype f] [Fintype g]
  {T U : f → Mat d} {X Y : Mat d} {c b e : ℝ}

theorem Capacity.restrict (h : Capacity T b) {a : g → f} (ha : Function.Injective a) :
    Capacity (fun i => T (a i)) b := by
  classical
  intro u
  let F : f → ℝ := fun i => energy ((T i)ᴴ *ᵥ u)
  have he : ∑ i, F (a i) = ∑ j ∈ univ.image a, F j := (sum_image ha.injOn).symm
  refine he.le.trans (le_trans ?_ (h u))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => energy_pos _)

theorem Tests.mono (h : Tests Y c) (h' : c ≤ e) : Tests Y e := by
  exact ⟨h.1.trans h', fun u v => (h.2 u v).trans
    (mul_le_mul_of_nonneg_right h' (add_nonneg (energy_pos u) (energy_pos v)))⟩

theorem Prices.mono (h : Prices X c) (h' : c ≤ e) : Prices X e :=
  ⟨h.1.trans h',fun Y _ ht => (h.2 Y _ ht).trans (mul_le_mul_of_nonneg_right h' ht.1)⟩

theorem Tests.zero : Tests (0 : Mat d) 0 := by
  exact ⟨le_rfl, fun u v => by simp⟩

theorem Prices.zero : Prices (0 : Mat d) 0 := by
  exact ⟨le_rfl, fun Y c hc => by simp [inner]⟩

def size (left : Bool) (X : Mat d) (e : ℝ) := if left then Prices X e else Tests X e

def shift (left : Bool) (T U : f → Mat d) (X : Mat d) :=
  if left then send T U X else receive T U X

def turn (left : Bool) (T : f → Mat d) : f → Mat d :=
  if left then fun i => (T i)ᴴ else T

variable {left : Bool}

theorem size.zero (left : Bool) : size left (0 : Mat d) 0 := by
  cases left
  · exact Tests.zero
  · exact Prices.zero

theorem size.add (h : size left X c) (h' : size left Y e) :
    size left (X+Y) (c+e) := by
  cases left
  · exact Tests.add h h'
  · exact Prices.add h h'

theorem size.mono (h : size left X c) (h' : c ≤ e) : size left X e := by
  cases left
  · exact Tests.mono h h'
  · exact Prices.mono h h'

theorem size.shift (h : size left X c) (hb : 0 ≤ b) (ht : Capacity T b)
    (hu : Capacity U b) : size left (Transfer.shift left T U X) (b*c) := by
  cases left
  · exact Tests.receive h hb ht hu
  · rw [mul_comm]
    exact Prices.send h hb ht hu

theorem shift_sub (left : Bool) (T U : f → Mat d) (X Y : Mat d) :
    shift left T U (X-Y) = shift left T U X - shift left T U Y := by
  cases left <;> simp [shift,send,receive,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib]

theorem size.update {Z : Mat d} (h : size left (X-Y) c)
    (hb : 0 ≤ b) (ht : Capacity T b) (hu : Capacity U b)
    (hr : size left (Z - Transfer.shift left T U X) e) :
    size left (Z - Transfer.shift left T U Y) (e + b*c) := by
  have hh := hr.add (h.shift hb ht hu)
  rw [shift_sub,sub_add_sub_cancel] at hh
  exact hh

end Strip.Transfer

end SquareBand
