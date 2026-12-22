module

public import XXZ.WeldMatch
public import XXZ.Sheet.Strip.Density

/-!
# Stationary edge tensors with separate positive weights at each end
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real SquareBand.Strip
open scoped MatrixOrder

variable {α I : Type} [Fintype α] [Fintype I] [DecidableEq I] {n : ℕ}

abbrev Rail (α : Type) (n : ℕ) := Fin (n+1) → α

structure RailSystem (α I : Type) [Fintype α] [Fintype I] [DecidableEq I] where
  L : α → Mat I
  R : α → Mat I
  edge : α → α → Mat I
  left : ∀ x, (L x).PosSemidef
  right : ∀ x, (R x).PosSemidef
  from_left : ∀ y, ∑ x, (edge x y)ᴴ * L x * edge x y = L y
  from_right : ∀ x, ∑ y, edge x y * R y * (edge x y)ᴴ = R x
  mass : 0 < ∑ x, trace (L x * R x)

def spanRows (T : α → α → Mat I) (s : Rail α n) :=
  (List.ofFn fun i : Fin n => T (s i.castSucc) (s i.succ)).prod

namespace RailSystem

variable (p : RailSystem α I)

def size := ∑ x, trace (p.L x * p.R x)

def atEnds (s : Rail α n) := CFC.sqrt (p.L (s 0)) * spanRows p.edge s * CFC.sqrt (p.R (s (Fin.last n)))

def mix (p : RailSystem α I) (n : ℕ) : Mat (Rail α n) :=
  Matrix.of fun s t => trace (p.atEnds s * (p.atEnds t)ᴴ)

theorem mix_psd (n : ℕ) : (p.mix n).PosSemidef := by
  have he : p.mix n = density (fun s : Rail α n => (p.atEnds s)ᴴ) 1 := by
    ext s t
    simp only [mix,density,of_apply,conjTranspose_conjTranspose,Matrix.mul_one]
  rw [he]
  exact density_positive _ (nonneg_iff_posSemidef.mp zero_le_one)

theorem mixed {s t : Rail α n} (hz : s 0 = t 0) (he : s (Fin.last n) = t (Fin.last n)) :
    p.mix n s t = trace (p.L (s 0) * spanRows p.edge s * p.R (s (Fin.last n)) *
      (spanRows p.edge t)ᴴ) := by
  let A := CFC.sqrt (p.L (s 0))
  let B := CFC.sqrt (p.R (s (Fin.last n)))
  let X := spanRows p.edge s
  let Y := spanRows p.edge t
  have ha : Aᴴ = A := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hb : Bᴴ = B := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have ha' : A*A = p.L (s 0) := CFC.sqrt_mul_sqrt_self _ (p.left _).nonneg
  have hb' : B*B = p.R (s (Fin.last n)) := CFC.sqrt_mul_sqrt_self _ (p.right _).nonneg
  simp only [mix,Matrix.of_apply,atEnds,← hz,← he]
  change trace (A*X*B*(A*Y*B)ᴴ) = _
  rw [conjTranspose_mul,conjTranspose_mul,hb,ha,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,trace_mul_comm _ A,← ha',← hb']
  simp only [X,Y,Matrix.mul_assoc]

omit [Fintype α]

def front (x : α) (s : Rail α n) : Rail α (n+1) := Fin.cons x s
def back (s : Rail α n) (x : α) : Rail α (n+1) := Fin.snoc s x

@[simp] theorem front_zero (x) (s : Rail α n) : front x s 0 = x := by simp [front]
@[simp] theorem front_succ (x) (s : Rail α n) (i) : front x s i.succ = s i := by simp [front]
@[simp] theorem front_last (x) (s : Rail α n) :
    front x s (Fin.last (n+1)) = s (Fin.last n) := front_succ x s (Fin.last n)
@[simp] theorem back_cast (x) (s : Rail α n) (i) : back s x i.castSucc = s i := by simp [back]
@[simp] theorem back_last (x) (s : Rail α n) : back s x (Fin.last (n+1)) = x := by simp [back]
@[simp] theorem back_zero (x) (s : Rail α n) : back s x 0 = s 0 := back_cast x s 0

theorem leading (T : α → α → Mat I) (x : α) (s : Rail α n) :
    spanRows T (front x s) = T x (s 0) * spanRows T s := by
  rw [spanRows,List.ofFn_succ,List.prod_cons]
  simp only [Fin.castSucc_zero,front_zero,front_succ,← Fin.succ_castSucc]
  rfl

theorem trailing (T : α → α → Mat I) (x : α) (s : Rail α n) :
    spanRows T (back s x) = spanRows T s * T (s (Fin.last n)) x := by
  rw [spanRows,List.ofFn_succ',List.concat_eq_append,List.prod_append]
  simp only [List.prod_singleton,back_cast,Fin.succ_castSucc,Fin.succ_last,back_last]
  rfl

end RailSystem

end XY.Square.Weld
