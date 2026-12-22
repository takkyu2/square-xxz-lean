module

public import XXZ.WeldPriceList

/-!
# One per-column bound from two lists of bonds and four seam values
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

namespace Bundle

variable (p : Bundle α I)

open XY.Square.Weld.Frame

variable (b : α → ℕ → ℤ) (g : p.Ready) (hb : ∀ x i, b x i = 0 ∨ b x i = 1)
variable {m h : ℕ}

def Across (k : ℕ) (r : ℝ) :=
  let u := mark k (right (3:Fin 7).castSucc)
  p.Boundary (n := 7) b k u u (2*r)

def Into (k j : ℕ) (r : ℝ) :=
  let x := dot (3:Fin (6+1)).castSucc
  p.Boundary (n := 6) b k (send k j x) (mark k (-x)) r

include hb in
theorem earn_across {k r} (ha : p.Across b k r) (i : Fin m) :
    r ≤ p.Z * (p.strip g b (m+7)).seamH (allRows (m+7+1)) k (right (offset i)) := by
  have he := mark_shift (right_lies (n := 7) (N := m+7) (l := i.val)
    (i := 3) (j := ⟨i.val+3,by omega⟩) rfl) k
  have hv := p.earn_boundary b g hb (by omega) ha he he rfl
  unfold Trial.seamH
  rw [mul_left_comm p.Z] at hv
  exact le_of_mul_le_mul_left hv (by norm_num : (0:ℝ) < 2)

include hb in
theorem earn_into {k j r} (ha : p.Into b k j r) (hne : k ≠ j) (i : Fin m) :
    r ≤ p.Z * (p.strip g b (m+7)).seamV (allRows (m+7+1)) k j (dot (offset i).castSucc) := by
  have he := dot_lies (n := 6) (l := i.val) (i := 3) (j := offset i) rfl
  exact p.earn_boundary b g hb (by omega) ha (send_shift he k j)
    (mark_shift (lies_neg he) k) (by simp [send,mark,hne])

structure Ledger (p : Bundle α I) (b : α → ℕ → ℤ) (h : ℕ) (e : ℝ) where
  H : ℕ → ℝ
  V : ℕ → ℝ
  X : ℕ → ℝ
  Y : ℕ → ℝ
  internalH : ∀ k ∈ Ico 1 h, p.Bond (n := 3) b (bulkH k) (H k)
  internalV : ∀ k ∈ Ico 1 (h-1), p.Bond (n := 2) b (bulkV k) (V k)
  baseH : p.Across b 0 (X 0)
  topH : p.Across b h (X h)
  baseV : p.Into b 0 1 (Y 0)
  topV : p.Into b h (h-1) (Y h)
  total : e ≤ ((∑ k ∈ Ico 1 h, H k) + X 0 + X h) +
    ((∑ k ∈ Ico 1 (h-1), V k) + Y 0 + Y h)

include hb in
theorem earned {e} (hh : 2 ≤ h) (L : p.Ledger b h e) : p.Earns b g h e := by
  intro m i
  unfold rating Trial.along Trial.inward
  simp only [mul_add,mul_sum]
  exact L.total.trans (add_le_add
    (add_le_add (add_le_add (sum_le_sum fun k hk => p.earn_horizontal b g (L.internalH k hk) i)
      (p.earn_across b g hb L.baseH i)) (p.earn_across b g hb L.topH i))
    (add_le_add (add_le_add (sum_le_sum fun k hk => p.earn_vertical b g (L.internalV k hk) i)
      (p.earn_into b g hb L.baseV (by decide) i)) (p.earn_into b g hb L.topV (by omega) i)))

include g in
theorem strictly {e c} (hh : 2 ≤ h) (hu : Upright b h)
    (hx : ∀ x y, p.M x y ≠ 0 → ∀ i, b x i = 0 ∨ b y i = 0) (L : p.Ledger b h e)
    (gain : c * (h * p.Z / 2 - p.population b h) < e) : c < Csquare :=
  p.beats b g hh hu hx (p.earned b g hu.digit hh L) gain

end Bundle

end XY.Square.Weld
