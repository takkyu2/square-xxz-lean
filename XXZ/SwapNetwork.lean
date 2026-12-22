module

public import XXZ.SwapSegment

/-!
# Pay for shifted occupation words by the overlap of their local supports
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

def Reaches (ψ : Wave (Site L)) (c : ℝ) (I : Finset (Arc L)) (n : ℕ) (x y : Site L)
    (σ : Config (Site L)) :=
  σ x = true → σ y = false → Chain (route ψ c x σ I) n x y

structure OneWay (ψ : Wave (Site L)) (a p r : ℝ) (x y : Site L) : Prop where
  bound : ∃ P : Config (Site L) → Prop, Sure ψ p P ∧
    (∀ σ, P σ → σ x = true → σ y = false → ‖ψ σ‖ ≤ a * ‖ψ (turn x y σ)‖) ∧
    ∀ f S, (∀ σ ∈ S, P σ ∧ σ x = true ∧ σ y = false) →
      ∑ σ ∈ S, jump ψ f (turn x y) σ ≤ r * action ψ univ f

def overlap (I : Finset (Arc L)) (U : Arc L → Finset (Edge L)) (b : ℝ) :=
  ∀ i, ((I.filter fun j => i ∈ U j).card:ℝ) ≤ b

theorem pass (hc : 0 ≤ c) (hr : 0 ≤ r) (ha : 1 ≤ c*a)
    {U : Arc L → Finset (Edge L)} (hb : overlap I U b)
    (he : ∀ i ∈ I, Safe ψ a p (fun f => r * action ψ (U i) f) (turn i.1 i.2))
    (hs : Sure ψ q (Reaches ψ c I n x y)) :
    OneWay ψ (c*a) (q+I.card*(c^2*p)) (n*(c^2*r)*b) x y := by
  have h := fun i hi => segment_bound (i:=i) hc (he i hi) x
  choose! P hP hC hF using h
  refine ⟨_,hs.mix (Sure.bunch I P hP),?_,?_⟩
  · intro σ hσ hx hy
    rw [← lift_out hx hy]
    apply (hσ.1 hx hy).reaches (P:=fun i => ‖ψ σ‖ ≤ c*a*‖ψ (lift x i σ)‖)
    · rw [lift_eq,toggle_twice]
      exact le_mul_of_one_le_left (norm_nonneg _) ha
    intro i j hij
    exact hC (i,j) hij.1 σ (hσ.2 _ hij.1) hij.2
  intro f S hS
  apply (sum_le_sum fun σ hσ =>
    ((hS σ hσ).1.1 (hS σ hσ).2.1 (hS σ hσ).2.2).route_cost
      (hS σ hσ).2.1 (hS σ hσ).2.2 f).trans
  rw [← mul_sum,sum_comm]
  have hj := sum_le_sum (s:=I) fun i hi =>
    hF i hi f S (fun σ hσ => (hS σ hσ).1.2 i hi)
  rw [← mul_sum] at hj
  have hi := hj.trans (mul_le_mul_of_nonneg_left (separate I U hb f) (by positivity))
  simp only [mul_assoc] at hi ⊢
  exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem OneWay.safe (hu : OneWay ψ a p r x y) (hv : OneWay ψ a p r y x)
    (ha : 1 ≤ a) : Safe ψ a (p+p) (fun f => (r+r) * action ψ univ f) (turn x y) := by
  obtain ⟨P,hP,hA,hF⟩ := hu.bound
  obtain ⟨Q,hQ,hB,hG⟩ := hv.bound
  have he : turn y x = turn x y := by rw [turn,turn,Equiv.swap_comm x]
  rw [he] at hB hG
  have hz (σ : Config (Site L)) (h : σ x = σ y) : turn x y σ = σ :=
    funext (Equiv.apply_swap_eq_self h)
  refine ⟨_,hP.mix hQ,?_,?_⟩
  · intro σ hσ
    by_cases h : σ x = σ y
    · rw [hz σ h]
      exact le_mul_of_one_le_left (norm_nonneg _) ha
    cases hx : σ x <;> cases hy : σ y
    · exact (h (hx.trans hy.symm)).elim
    · exact hB σ hσ.2 hy hx
    · exact hA σ hσ.1 hx hy
    exact (h (hx.trans hy.symm)).elim
  intro f S hS
  rw [add_mul]
  have hr := hF f (S.filter fun σ => σ x = true ∧ σ y = false)
    (fun σ hi => ⟨(hS σ (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩)
  have hs := hG f (S.filter fun σ => σ y = true ∧ σ x = false)
    (fun σ hi => ⟨(hS σ (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩)
  apply le_trans _ (add_le_add hr hs)
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun σ _ => ?_
  by_cases h : σ x = σ y
  · simp [jump,hz σ h]
  cases hx : σ x <;> cases hy : σ y <;> simp_all

end XY.Square.SwapTail
