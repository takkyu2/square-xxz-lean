module

public import XXZ.SwapChain

/-!
# An edge estimate after removing the particle at the initial point
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {F : Finset (Edge L)} {m k : ℕ} {e d : Perm (Site L)} {x y z : Site L}
  {ψ : Wave (Site L)} {f : Test (Site L)} {p r a b : ℝ}
  {σ τ : Config (Site L)} {T : Finset (Site L)} {q : ℝ}
  {I : Finset (Site L × Site L)} {S : Finset (Config (Site L))}

abbrev Arc (L : ℕ) := Site L × Site L

def Link (ψ : Wave (Site L)) (c : ℝ) (x : Site L) (σ : Config (Site L))
    (i j : Site L) := Ready ψ c x σ i ∧ toggle x σ j = false

def segment (ψ : Wave (Site L)) (c : ℝ) (x : Site L) (f : Test (Site L))
    (σ : Config (Site L)) (i : Arc L) :=
  if Link ψ c x σ i.1 i.2 then ‖ψ σ‖^2 * (f (lift x i.1 σ) - f (lift x i.2 σ))^2 else 0

def route (ψ : Wave (Site L)) (c : ℝ) (x : Site L) (σ : Config (Site L))
    (I : Finset (Arc L)) := fun i j => (i,j) ∈ I ∧ Link ψ c x σ i j

theorem Chain.route_cost (hc : Chain (route ψ c x σ I) n x y)
    (hx : σ x = true) (hy : σ y = false) (f : Test (Site L)) :
    jump ψ f (turn x y) σ ≤ n * ∑ i ∈ I, segment ψ c x f σ i := by
  have he := hc.squared (fun j => f (lift x j σ))
    (I:=I.filter fun i => Link ψ c x σ i.1 i.2) (fun _ _ hi => mem_filter.mpr hi)
  rw [lift_out hx hy,lift_eq,toggle_twice] at he
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq
  rw [mul_left_comm, mul_sum]
  simp only [segment,← sum_filter]

theorem segment_bound {i : Arc L} (hc : 0 ≤ c)
    (he : Safe ψ a p (fun f => r * action ψ F f) (turn i.1 i.2)) (x : Site L) :
    ∃ P : Config (Site L) → Prop, Sure ψ (c^2*p) P ∧
      (∀ σ, P σ → Link ψ c x σ i.1 i.2 → ‖ψ σ‖ ≤ c*a*‖ψ (lift x i.2 σ)‖) ∧
      ∀ f S, (∀ σ ∈ S, P σ) → ∑ σ ∈ S, segment ψ c x f σ i ≤ (c^2*r)*action ψ F f := by
  obtain ⟨P,hp,hu,hw⟩ := he.exists_set
  have ht (σ) (h : Link ψ c x σ i.1 i.2) :
      turn i.1 i.2 (lift x i.1 σ) = lift x i.2 σ :=
    turn_flip (h.1.1.trans h.2.symm)
  refine ⟨_,hp.carry (lift x i.1) hc,?_,?_⟩
  · intro σ hσ hl
    have hv := hu _ (hσ hl.1.2)
    rw [ht σ hl] at hv
    rw [mul_assoc]
    exact hl.1.2.trans (mul_le_mul_of_nonneg_left hv hc)
  intro f S hS
  let T := S.filter fun σ => Link ψ c x σ i.1 i.2
  have hm := hw f (T.map (lift x i.1).toEmbedding) (by
    intro u h
    obtain ⟨σ,hσ,rfl⟩ := mem_map.mp h
    obtain ⟨hs,hl⟩ := mem_filter.mp hσ
    exact hS σ hs hl.1.2)
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (sq_nonneg c))
  simp only [segment,← sum_filter,sum_map,mul_sum,Equiv.toEmbedding_apply,jump]
  apply sum_le_sum
  intro σ hσ
  have hl := (mem_filter.mp hσ).2
  rw [ht σ hl,← mul_assoc,← mul_pow c]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hl.1.2 _) (sq_nonneg _)

theorem Chain.reaches {X : Type} {R : X → X → Prop} {n : ℕ} {x y : X} (h : Chain R n x y)
    {P : X → Prop} (hx : P x) (hs : ∀ i j, R i j → P j) : P y := by
  induction h with
  | stop => exact hx
  | put h _ ih => exact ih (hs _ _ h)

end XY.Square.SwapTail
