module

public import XXZ.WeldShift

/-!
# An unchanged pair of end columns removes all exterior records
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

variable {C J X : Type} [Fintype C] [AddCommGroup X]

def insert (a : C × J → Rail α n) (y : (F.Ext × C) × J) :=
  F.cut (y.1.1,a (y.1.2,y.2))

omit [Fintype C] in
theorem insert_injective {a : C × J → Rail α n} (ha : Function.Injective a) :
    Function.Injective (F.insert a) := by
  intro i j h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (F.cut.injective h)
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj (ha h₂)
  exact Prod.ext (Prod.ext h₁ h₃) h₄

def sumInside (p : RailSystem α I) (a : C × J → Rail α n) : Matrix J J ℝ :=
  Matrix.of fun i j => ∑ c, p.mix n (a (c,i)) (a (c,j))

def Keeps (a : C × J → Rail α n) :=
  ∀ c i j, a (c,i) 0 = a (c,j) 0 ∧ a (c,i) (Fin.last n) = a (c,j) (Fin.last n)

theorem reduced (O : Rail α N → Tape X) (a : C × J → Rail α n) (ha : Keeps a) :
    (p.record O).compress (F.insert a) univ = p.size⁻¹ • sumInside p a := by
  ext i j
  rw [Ensemble.compress_entry,Fintype.sum_prod_type,sum_comm,Matrix.smul_apply,
    sumInside,Matrix.of_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  change (∑ x, p.size⁻¹ * p.mix N (F.cut (x,a (c,i))) (F.cut (x,a (c,j)))) = _
  rw [← mul_sum,F.mass (a (c,i)) (a (c,j)) (ha c i j).1 (ha c i j).2]

theorem extend_pair (O : Rail α N → Tape X) (a b : Rail α n) (h₀ : a 0 = b 0)
    (h₁ : a (Fin.last n) = b (Fin.last n)) :
    ∑ x, (p.record O).law (F.cut (x,a)) (F.cut (x,b)) = p.size⁻¹ * p.mix n a b := by
  simp only [RailSystem.record,Matrix.smul_apply,smul_eq_mul,← mul_sum]
  rw [F.mass a b h₀ h₁]

variable {R : Type} {a b : R → Rail α n} {z : Finset R}

def index (a : R → Rail α n) (i : F.Ext × R) := F.cut (i.1,a i.2)

theorem index_inj (ha : Set.InjOn a z) : Set.InjOn (F.index a) ↑((univ : Finset F.Ext) ×ˢ z) := by
  intro i hi j hj e
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (F.cut.injective e)
  exact Prod.ext h₁ (ha (mem_product.mp hi).2 (mem_product.mp hj).2 h₂)

theorem rule (O : Rail α N → Tape X) {U : Tape X}
    (ha : Set.InjOn a z) (hb : Set.InjOn b z)
    (he : ∀ i ∈ z, a i 0 = b i 0 ∧ a i (Fin.last n) = b i (Fin.last n))
    (h : ∀ x, ∀ i ∈ z, O (F.cut (x,b i)) = O (F.cut (x,a i)) + U) :
    ∑ i ∈ z, p.mix n (a i) (b i) ≤ p.size * (p.record O).trial.jump U := by
  have hh := (p.record O).match_jump (F.index_inj ha) (F.index_inj hb) (u := U)
    (fun i hi => h _ _ (mem_product.mp hi).2)
  rw [sum_product,sum_comm] at hh
  rw [← div_le_iff₀' (show 0 < p.size from p.mass),div_eq_inv_mul,mul_sum]
  refine le_trans ?_ ((le_abs_self _).trans hh)
  exact le_of_eq (sum_congr rfl fun i hi =>
    (F.extend_pair O _ _ (he i hi).1 (he i hi).2).symm)

end Frame

end XY.Square.Weld
