module

public import XXZ.SwapProbability

/-!
# Composition of finite changes with amplitude and Dirichlet costs
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {X : Type} {u v : Wave X} {σ : Config X} {P Q : Config X → Prop}
  {S T : Finset (Config X)} {r a b : ℝ} {ψ : Wave (Site L)}

abbrev Perm (X : Type) := Equiv.Perm (Config X)
abbrev Test (X : Type) := Config X → ℝ

def jump (u : Wave X) (f : Test X) (e : Perm X) (σ : Config X) :=
  ‖u σ‖^2 * (f σ - f (e σ))^2

structure Safe (u : Wave X) (c p : ℝ) (fee : Test X → ℝ) (e : Perm X) : Prop where
  exists_set : ∃ P : Config X → Prop, Sure u p P ∧
    (∀ σ, P σ → ‖u σ‖ ≤ c * ‖u (e σ)‖) ∧
    ∀ f S, (∀ σ ∈ S, P σ) → ∑ σ ∈ S, jump u f e σ ≤ fee f

variable {e d : Perm X} {w z : Test X → ℝ} {p q : ℝ}

theorem Safe.refl (u : Wave X) :
    Safe u 1 0 (fun _ => 0) (Equiv.refl _) := by
  refine ⟨fun _ => True,Sure.valid u (fun _ => trivial),fun _ _ => by simp,?_⟩
  intro f S _
  simp [jump]

theorem Safe.extend (h : Safe u c p w e) (hc : c ≤ a) (hp : p ≤ b) (hw : ∀ f, w f ≤ z f) :
    Safe u a b z e := by
  obtain ⟨P,hP,hQ,hR⟩ := h.exists_set
  exact ⟨P,hP.mono hp (fun _ hi => hi),fun i hi =>
    (hQ i hi).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)),
    fun f T hT => (hR f T hT).trans (hw _)⟩

theorem Safe.trans (h : Safe u c p w e) (g : Safe u a q z d) (hc : 0 ≤ c) :
    Safe u (c*a) (p+c^2*q) (fun f => 2*(w f+c^2*z f)) (e.trans d) := by
  obtain ⟨P,hP,hC,hF⟩ := h.exists_set
  obtain ⟨Q,hQ,hA,hG⟩ := g.exists_set
  refine ⟨_,hQ.under hP e hc hC,?_,?_⟩
  · intro i hi
    rw [mul_assoc]
    exact (hC i hi.1).trans (mul_le_mul_of_nonneg_left (hA _ hi.2) hc)
  intro f S hS
  have hv := hF f S (fun i hi => (hS i hi).1)
  have hx := hG f (S.map e.toEmbedding) (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    exact (hS j hj).2)
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add hv
    (mul_le_mul_of_nonneg_left hx (sq_nonneg c))) (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_map,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i hi
  change jump u f (e.trans d) i ≤ 2 * (jump u f e i + c^2 * jump u f d (e i))
  have hm := pow_le_pow_left₀ (norm_nonneg _) (hC i (hS i hi).1) 2
  rw [mul_pow] at hm
  simp only [jump,Equiv.trans_apply]
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (f (e i) - f (d (e i)))),
    mul_nonneg (sq_nonneg ‖u i‖) (sq_nonneg (f i - 2*f (e i) + f (d (e i))))]

variable [Fintype X]

def debit (u : Wave X) (f : Test X) (e : Perm X) :=
  ∑ σ, ‖u σ‖ * ‖u (e σ)‖ * (f σ - f (e σ))^2

theorem debit_pos (u : Wave X) (f : Test X) (e : Perm X) : 0 ≤ debit u f e :=
  sum_nonneg fun σ _ => by positivity

theorem Safe.edge (hc : 0 ≤ c)
    (he : Sure u p (fun σ => ‖u σ‖ ≤ c * ‖u (e σ)‖)) :
    Safe u c p (fun f => c * debit u f e) e := by
  refine ⟨_,he,fun _ hi => hi,?_⟩
  intro f S hS
  rw [debit,mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => by positivity))
  intro i hi
  unfold jump
  rw [sq ‖u i‖,← mul_assoc c, mul_left_comm c]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS i hi)
    (norm_nonneg _)) (sq_nonneg _)

end XY.Square.SwapTail
