module

public import XXZ.StrandPowers
public import XXZ.ShearTail

/-!
# The crossing polynomial and its reciprocal-root second moment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crossing

open Polynomial Upper

variable {u : Multiset ℂ} {p q : ℂ[X]} {n d k : ℕ} {x a b s t r ε : ℝ} {w z : ℂ}

def form (u : Multiset ℂ) : ℂ[X] := (u.map (fun z => 1 + X*C z)).prod

theorem form_step (w : ℂ) (u : Multiset ℂ) :
    form (w ::ₘ u) = form u + X*(C w * form u) := by
  rw [form,Multiset.map_cons,Multiset.prod_cons,add_mul,one_mul,mul_assoc]
  rfl

theorem form_zero (u : Multiset ℂ) : (form u).coeff 0 = 1 := by
  induction u using Multiset.induction_on with
  | empty => simp [form]
  | cons w u ih => rw [form_step,coeff_add,coeff_X_mul_zero,ih,add_zero]

theorem form_next (w : ℂ) (u : Multiset ℂ) (n : ℕ) :
    (form (w ::ₘ u)).coeff (n+1) = (form u).coeff (n+1) + w*(form u).coeff n := by
  rw [form_step,coeff_add,coeff_X_mul,coeff_C_mul]

theorem form_degree (u : Multiset ℂ) : (form u).natDegree ≤ u.card := by
  induction u using Multiset.induction_on with
  | empty => simp [form]
  | cons w u ih =>
    rw [form_step,Multiset.card_cons]
    apply natDegree_add_le_of_degree_le (by omega)
    refine natDegree_mul_le.trans ?_
    exact (Nat.add_le_add natDegree_X_le
      (natDegree_mul_le.trans (Nat.add_le_add (show (C w).natDegree ≤ 0 by simp) ih))).trans (by omega)

def spread (u : Multiset ℂ) := (((form u).coeff 1)^2-2*(form u).coeff 2).re

theorem spread_step (hw : w.im = 0) (u : Multiset ℂ) :
    spread (w ::ₘ u) = spread u + ‖w‖^2 := by
  rw [spread,spread,form_next w u 0,form_next w u 1,form_zero]
  have he : (w^2).re = ‖w‖^2 := by
    rw [Complex.sq_norm,sq,Complex.mul_re,Complex.normSq_apply,hw]; ring
  rw [← he,← Complex.add_re]
  congr 1
  ring

theorem form_factor (hu : ∀ z ∈ u, z ≠ 0) :
    (u.map (fun z => X-C z)).prod =
    C (u.map (fun z => 0-z)).prod * form (u.map (fun z => -z⁻¹)) := by
  induction u using Multiset.induction_on with
  | empty => simp [form]
  | cons w u ih =>
    rw [Multiset.forall_mem_cons] at hu
    simp only [Multiset.map_cons,Multiset.prod_cons,ih hu.2,map_mul]
    have hh := hu.1
    rw [form_step,zero_sub w,map_neg,map_neg]
    have he : C w * C w⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel₀ hh,map_one]
    linear_combination -(X*C (u.map (fun z => 0-z)).prod * form (u.map (fun z => -z⁻¹))) * he

theorem factor (h : Free p) (h₀ : p.eval 0 ≠ 0)
    (hc : ∀ z : ℂ, p.eval (conj z) = conj (p.eval z)) :
    ∃ u : Multiset ℂ, u.card = p.natDegree ∧ (∀ z ∈ u, z.im = 0) ∧
      p = C (p.eval 0) * form u := by
  have hs := IsAlgClosed.splits p
  refine ⟨p.roots.map (fun z => -z⁻¹),by rw [Multiset.card_map,hs.natDegree_eq_card_roots],?_,?_⟩
  · intro w hw
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hw
    have hh := h.lower hz
    have ht : conj z ∈ p.roots := (mem_roots h.ne).mpr (by
      change p.eval (conj z) = 0
      rw [hc,show p.eval z = 0 from (mem_roots h.ne).mp hz,map_zero])
    have hu := h.lower ht
    rw [Complex.conj_im] at hu
    rw [Complex.neg_im,Complex.inv_im,show z.im = 0 by linarith]
    simp
  have hu : ∀ z ∈ p.roots, z ≠ 0 := by
    rintro _ hz rfl
    exact h₀ ((mem_roots h.ne).mp hz)
  rw [hs.eval_eq_prod_roots 0,map_mul,mul_assoc,← form_factor hu]
  exact hs.eq_prod_roots

end XY.Square.Crossing
