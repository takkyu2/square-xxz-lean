module

public import XXZ.PassRates

/-!
# Averaging over an occupation-dependent choice of insertion sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pass

open Finset SwapTail Matrix
open scoped ComplexOrder

variable {X : Type} [Fintype X] {u : Wave X} {e : Perm X} {f : SwapTail.Test X}
  {S T : Finset (Config X)} {n j k m L R : ℕ} {a b p c t K μ h E δ C D : ℝ}
  {ψ : Wave (Site L)} {F : Finset (Edge L)} {d : Perm (Site L)} {g : SwapTail.Test (Site L)}
  {x y z : Site L} {i : Edge L} {σ : Config (Site L)}

open XY.Square.Tile

theorem partition {I : Type} (U : Finset I) (l : Config X → I) (P : Config X → Prop)
    (f : Config X → ℝ)
    (hl : ∀ σ, P σ → l σ ∈ U)
    (hp : ∀ σ, ¬P σ → f σ = 0)
    (hh : ∀ i ∈ U, ∀ T : Finset (Config X), (∀ σ ∈ T, P σ ∧ l σ = i) →
      ∑ σ ∈ T, ‖u σ‖^2 * f σ ≤ a) :
    Cut.mean u f ≤ U.card * a := by
  have he : ∀ σ, ‖u σ‖^2 * f σ =
      ∑ i ∈ U, if P σ ∧ l σ = i then ‖u σ‖^2 * f σ else 0 := by
    intro σ
    by_cases h : P σ
    · simp [h,hl _ h]
    simp [h,hp _ h]
  unfold Cut.mean
  rw [sum_congr rfl (fun σ _ => he σ)]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter]
  exact hh i hi _ (fun _ hσ => (mem_filter.mp hσ).2)

def site (L d n : ℕ) (i : Point) (k : ℕ) := atSite L (tap d n i k)

def ok (ψ : Wave (Site L)) (δ : ℝ) (d n R : ℕ) :=
  Cut.passable ψ δ (cloud L d n) (Tile.Grid R)

def select (ψ : Wave (Site L)) (δ : ℝ) (d n : ℕ) (σ : Config (Site L)) (i : Point) :=
  if h : ∃ k < n, δ < Shear.rate ψ σ (site L d n i k) false then h.choose else 0

def probe (ψ : Wave (Site L)) (δ : ℝ) (d n : ℕ)
    (g : SwapTail.Test (Site L)) (σ : Config (Site L)) (i : Point) :=
  let k := select ψ δ d n σ i
  change g (site L d n i k) σ - ↑(d*k:ℕ)

variable {d₀ : ℕ} {u₀ v₀ : Point}

theorem picked (hi : Tile.Grid R u₀) (h : ok ψ δ d₀ n R σ u₀) :
    select ψ δ d₀ n σ u₀ < n ∧
    δ < Shear.rate ψ σ (site L d₀ n u₀ (select ψ δ d₀ n σ u₀)) false := by
  have he : ∃ k < n, δ < Shear.rate ψ σ (site L d₀ n u₀ k) false := by
    obtain ⟨z,hz,hz'⟩ := h hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    exact ⟨k,mem_range.mp hk,hz'⟩
  rw [select,dite_eq_left he]
  exact he.choose_spec

theorem end_cost (hd : 0 < δ) (ha : 0 ≤ a) (hu : mass ψ = 1)
    (hf : ∀ x, debit ψ g (flipPerm x) ≤ a^2) (hi : Tile.Grid R u₀) (d : ℕ) (n : ℕ) :
    Cut.mean ψ (fun σ => Cut.endpoint (ok ψ δ d n R σ) (probe ψ δ d n g σ) u₀)
      ≤ n * (Real.sqrt δ⁻¹*a + ↑(d*n:ℕ)) := by
  have hc : ((range n).card:ℝ) = n := by rw [card_range]
  conv_rhs => lhs; rw [← hc]
  apply partition (range n) (fun σ => select ψ δ d n σ u₀) (fun σ => ok ψ δ d n R σ u₀)
  · exact fun σ h => mem_range.mpr (picked hi h).1
  · exact fun σ h => ite_eq_right h
  intro k hk T hT
  let x := site L d n u₀ k
  have hh := flip_cost hd ha (hf x) hu T (fun σ hσ => by
    have he := (picked hi (hT σ hσ).1).2
    rwa [(hT σ hσ).2] at he)
  have hm : wt ψ T ≤ 1 := (wt_mono ψ (subset_univ T)).trans_eq hu
  have hv := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) (d*n)) hm
  apply le_trans _ (add_le_add hh hv)
  rw [wt,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun σ hσ => ?_
  obtain ⟨hp,he⟩ := hT σ hσ
  rw [Cut.endpoint,ite_eq_left hp,probe]
  rw [he,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (d*k))]
  exact add_le_add_right (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (mem_range.mp hk).le)) _

end XY.Square.Pass
