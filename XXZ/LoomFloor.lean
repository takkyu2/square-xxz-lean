module

public import XXZ.LoomScan
public import XXZ.Sheet.Strip.Rounding

/-!
# A certified shift of 174 bits gives one signed 64-bit lane per final component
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

set_option exponentiation.threshold 1024

def Approx (X : Rows) (A : RM 19) :=
  X.length = 19 ∧ ∀ i j : V, |A i j - (val 64 X i j : ℝ) / 2^69| ≤ 1/2^69

theorem approximate {X Y : Rows} {A : RM 19} (he : Packs 338 243 X A)
    (hc : cuts 338 64 19 5 174 X Y) : Approx Y A := by
  refine ⟨(cuts.length hc).symm.trans he.1,?_⟩
  intro i j
  have hf : val 64 Y i j = val 338 X i j / 2^174 :=
    cuts.entry (by decide) (by decide) (by decide) hc (he.1.symm ▸ i.isLt) j.isLt
  rw [he.2,packReal,Matrix.smul_apply,smul_eq_mul]
  change |(2^243:ℝ)⁻¹ * (val 338 X i j : ℝ) - _| ≤ _
  rw [hf]
  have hv := floor_error (val 338 X i j) (2^174) (by positivity)
  push_cast at hv
  rw [abs_le] at hv ⊢
  constructor <;> norm_num at * <;> linarith only [hv]

theorem Approx.turn {X : Rows} {A : RM 19} (h : Approx X A) :
    Approx (trans 19 64 X) Aᴴ := by
  refine ⟨trans_size ..,?_⟩
  intro i j
  rw [conjTranspose_apply,star_trivial,trans,swap_at (by decide) (by decide)
    (by rw [h.1]; decide) (h.1.symm ▸ j.isLt) i.isLt]
  exact h.2 j i

variable (h : ∀ i : Site, p.Suitable i)

theorem leaf_checked {u : ℤ} {f : Chart} {F : Forks} {x y : Branch} {i : High} {X : Rows}
    (hf : ∀ r, p.Forked h k u f F x.2 y.2 r)
    (hc : cuts 338 64 19 5 174 (p.leaves f F x y i) X) :
    Approx X (leg (p.bundle h) p.display k f u x y i) :=
  approximate (p.leaf_read h hf) hc

end Board

end XY.Square.Weld.Loom
