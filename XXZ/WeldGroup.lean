module

public import XXZ.WeldGain

/-!
# Reduced density matrices with a fixed external record
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real
open scoped MatrixOrder

variable {I J C X : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype C] [AddCommGroup X]

structure Moves (I : Type) where
  edges : Finset (I × I)
  left : Set.InjOn (@Prod.fst I I) (edges : Set (I × I))
  right : Set.InjOn (@Prod.snd I I) (edges : Set (I × I))

def Moves.op (r : Moves I) : Matrix I I ℝ :=
  ∑ e ∈ r.edges, (2:ℝ)⁻¹ • (Matrix.single e.1 e.2 1 + Matrix.single e.2 e.1 1)

theorem Moves.price (r : Moves I) {H : Matrix I I ℝ} (hp : H.PosSemidef) :
    (H*r.op).trace = ∑ e ∈ r.edges, H e.1 e.2 := by
  rw [op,Matrix.mul_sum,trace_sum]
  refine sum_congr rfl fun e _ => ?_
  have ht : H e.2 e.1 = H e.1 e.2 := by
    simpa using congrArg (fun M : Matrix I I ℝ => M e.1 e.2) hp.isHermitian.eq
  rw [Matrix.mul_smul,trace_smul,Matrix.mul_add,trace_add]
  have hm (x y : I) : trace (H * Matrix.single x y (1:ℝ)) = H y x := by
    simp [trace,Matrix.mul_apply,Matrix.single_apply,ite_and]
  rw [hm,hm,ht,smul_eq_mul]
  ring

namespace Ensemble

variable (p : Ensemble J X) (a : C × I → J)

def compress (z : Finset C) := ∑ c ∈ z, p.law.submatrix (fun i => a (c,i)) (fun i => a (c,i))

omit [DecidableEq I] [Fintype C] [Fintype I] in
theorem compress_psd (z) : (p.compress a z).PosSemidef := by
  exact nonneg_iff_posSemidef.mp (sum_nonneg fun i _ => (p.psd.submatrix (fun j => a (i,j))).nonneg)

omit [DecidableEq I] [Fintype C] [Fintype I] in
theorem compress_entry (z) (i j : I) : p.compress a z i j =
    ∑ c ∈ z, p.law (a (c,i)) (a (c,j)) := by
  simp [compress,Matrix.sum_apply]

omit [Fintype C] in
theorem compress_match (ha : Function.Injective a) {z : Finset C}
    (q : Moves I) {h : ℕ} {x : X} {u : Tape X}
    (hs : ∀ c ∈ z, ∀ e ∈ q.edges, p.out (a (c,e.1)) h = x)
    (he : ∀ c ∈ z, ∀ e ∈ q.edges, p.out (a (c,e.2)) = p.out (a (c,e.1)) + u) :
    |trace (p.compress a z * q.op)| ≤ p.trial.entry h x u := by
  let v : C × (I × I) → J := fun j => a (j.1,j.2.1)
  let w : C × (I × I) → J := fun j => a (j.1,j.2.2)
  have hv : Set.InjOn v ↑(z ×ˢ q.edges) := by
    intro i hi j hj e
    have h₁ := ha e
    exact Prod.ext ((Prod.mk.inj h₁).1) (q.left (mem_product.mp hi).2
      (mem_product.mp hj).2 ((Prod.mk.inj h₁).2))
  have hw : Set.InjOn w ↑(z ×ˢ q.edges) := by
    intro i hi j hj e
    have h₁ := ha e
    exact Prod.ext ((Prod.mk.inj h₁).1) (q.right (mem_product.mp hi).2
      (mem_product.mp hj).2 ((Prod.mk.inj h₁).2))
  have hh := p.match_entry hv hw h x (u := u)
    (fun i hi => he _ (mem_product.mp hi).1 _ (mem_product.mp hi).2)
    (fun i hi => hs _ (mem_product.mp hi).1 _ (mem_product.mp hi).2)
  rw [sum_product,sum_comm] at hh
  rw [q.price (p.compress_psd a z)]
  simp_rw [p.compress_entry]
  exact hh

omit [DecidableEq I] [Fintype C] [Fintype I] in
theorem compress_diag (ha : Function.Injective a) {z : Finset C} {U : Finset I}
    {h : ℕ} {x : X} (hs : ∀ c ∈ z, ∀ i ∈ U, p.out (a (c,i)) h = x) :
    ∑ i ∈ U, p.compress a z i i ≤ p.trial.row h x := by
  have hv : Set.InjOn a ↑(z ×ˢ U) := ha.injOn
  have hh := p.match_entry hv hv h x (u := 0) (by simp)
    (fun i hi => hs _ (mem_product.mp hi).1 _ (mem_product.mp hi).2)
  rw [sum_product,sum_comm] at hh
  simp_rw [p.compress_entry]
  exact (le_abs_self _).trans hh

end Ensemble

end XY.Square.Weld
