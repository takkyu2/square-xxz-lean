module

public import XXZ.WeldGate

/-!
# The physical boundary row viewed in any local window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

namespace Frame

variable {p : RailSystem α I} {N l : ℕ} (F : Frame p n N l)

def FitsAt (l : ℕ) (x : Bar (N+1)) (z : Rail ℤ n) :=
  ∀ (i : Fin (n+1)) (j : Fin (N+1)), j.val = l+i.val → x j.castSucc = z i

def Cylinder (N l : ℕ) (z : Rail ℤ n) := (allRows (N+1)).filter fun x => FitsAt l x z

def rowAt (b : α → ℕ → ℤ) (k : ℕ) (s : Rail α n) : Rail ℤ n := fun i => b (s i) k

theorem reads (b : α → ℕ → ℤ) (k) (x) (s : Rail α n) :
    FitsAt l (showRow b (F.cut (x,s)) k) (rowAt b k s) := by
  intro i j e
  rw [show_at,F.read _ _ i j e,rowAt]

theorem unique {x : Bar (N+1)} {q z : Rail ℤ n} (hl : l+n ≤ N)
    (hx : FitsAt l x q) (hz : FitsAt l x z) : q = z := by
  funext i
  let j : Fin (N+1) := ⟨l+i.val,by omega⟩
  exact (hx i j rfl).symm.trans (hz i j rfl)

theorem sees (b : α → ℕ → ℤ) (k) (x) (s : Rail α n) (z : Rail ℤ n) :
    FitsAt l (showRow b (F.cut (x,s)) k) z ↔ rowAt b k s = z := by
  exact ⟨unique F.fits (F.reads b k x s),fun e => e ▸ F.reads b k x s⟩

include F in
theorem weight_at (b : α → ℕ → ℤ) (k) (z : Rail ℤ n) :
    ∑ y : Rail α N, (if FitsAt l (showRow b y k) z then p.mix N y y else 0) =
      ∑ s : Rail α n, if rowAt b k s = z then p.mix n s s else 0 := by
  rw [← F.cut.sum_comp (fun y => if FitsAt l (showRow b y k) z then p.mix N y y else 0),
    Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases he : rowAt b k s = z
  · simp only [ite_eq_left he,ite_eq_left ((F.sees b k _ s z).mpr he)]
    exact F.mass s s rfl rfl
  rw [ite_eq_right he]
  exact sum_eq_zero fun x _ => ite_eq_right (mt (F.sees b k x s z).mp he)

include F in
theorem weight_bound (b : α → ℕ → ℤ) (k) (z : Rail ℤ n) (U : Finset (Bar (N+1)))
    (hw : ∀ x ∈ U, FitsAt l x z) :
    p.size * ∑ x ∈ U, (p.opening b N).row k x ≤
      ∑ s : Rail α n, if rowAt b k s = z then p.mix n s s else 0 := by
  let q := p.record (showRow (n := N) b)
  change p.size * (∑ x ∈ U, q.trial.row k x) ≤ _
  simp_rw [q.cylinder]
  rw [sum_comm,mul_sum,← F.weight_at b k z]
  refine sum_le_sum fun y _ => ?_
  have hp : 0 < p.size := p.mass
  have eq : p.size * q.law y y = p.mix N y y := by
    rw [show q.law y y = p.size⁻¹ * p.mix N y y by rfl,mul_inv_cancel_left₀ hp.ne']
  by_cases hy : q.out y k ∈ U
  · have hu : FitsAt l (showRow b y k) z := hw _ hy
    rw [ite_eq_left hu]
    rw [sum_eq_single_of_mem (q.out y k) hy (by intro j _ hj; rw [ite_eq_right hj.symm]),ite_eq_left (Eq.refl _),eq]
  rw [sum_eq_zero (by
    intro x hx
    exact ite_eq_right (show q.out y k ≠ x from fun e => hy (e.symm ▸ hx))),mul_zero]
  exact ite_nonneg (p.mix_psd N).diag_nonneg le_rfl

end Frame

end XY.Square.Weld
