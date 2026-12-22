module

public import XXZ.TileRecord

/-!
# Covariance row budgets along separated branches
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tile

open Finset SwapTail

variable {n j k m L : ℕ} {b : ℕ → ℕ} {o u v x y i : Point} {P Q : Point → Prop}
  {t K μ h E δ a p q s : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ} {A B S : Leaves}

def samples (U : Point → Finset (Site L)) (S : Leaves) := S.biUnion U

def cross (ψ : Wave (Site L)) (x y : Site L) := (ev ψ (W x * W y)).re

structure Plan (ψ : Wave (Site L)) (δ : ℝ) (U : Point → Finset (Site L))
    (V : Point → Prop) (n : ℕ) (b : ℕ → ℕ) (k : ℕ) (r c : ℕ → ℝ) : Prop where
  size : ∀ x, V x → (U x).card = n
  magnet : ∀ x, V x → ∀ i ∈ U x, 8*δ ≤ (ev ψ (ladder i false)).re
  initial : ∀ x, V x → ∀ i ∈ U x, ∑ l ∈ U x, cross ψ i l ≤ r 0
  separate : ∀ j < k, ∀ x y, V x → V y → Far (units b j) x y →
    Disjoint (U x) (U y) ∧ ∀ i ∈ U x, ∀ l ∈ U y, cross ψ i l ≤ c j
  cost : ∀ j < k, r j + ↑(n*2^j : ℕ)*c j ≤ r (j+1)
  total : ∀ j ≤ k, r j ≤ 2

theorem samples_iff {i : Site L} : i ∈ samples U S ↔ ∃ x ∈ S, i ∈ U x := mem_biUnion

theorem Plan.separated (H : Plan ψ δ U V n b k r c) (hj : j < k)
    (ha : ∀ x ∈ A, V x) (hc : ∀ x ∈ B, V x)
    (hn : ∀ x ∈ A, ∀ y ∈ B, Far (units b j) x y) :
    Disjoint (samples U A) (samples U B) ∧
    ∀ i ∈ samples U A, ∀ l ∈ samples U B, cross ψ i l ≤ c j := by
  have he := fun x hx y hy => H.separate _ hj x y (ha x hx) (hc y hy) (hn x hx y hy)
  constructor
  · refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨x,hx,hi⟩ := samples_iff.mp hi
    obtain ⟨y,hy,hi'⟩ := samples_iff.mp hi'
    exact disjoint_left.mp (he x hx y hy).1 hi hi'
  intro i hi l hl
  obtain ⟨x,hx,hi⟩ := samples_iff.mp hi
  obtain ⟨y,hy,hl⟩ := samples_iff.mp hl
  exact (he x hx y hy).2 _ hi _ hl

def Row (ψ : Wave (Site L)) (T : Finset (Site L)) (d : ℝ) :=
  ∀ i ∈ T, ∑ l ∈ T, cross ψ i l ≤ d

theorem add_rows {T G : Finset (Site L)} (h : Row ψ T p) (hg : G.card = m)
    (he : ∀ i ∈ T, ∀ l ∈ G, cross ψ i l ≤ q) (hd : Disjoint T G)
    (hc : p + m*q ≤ a) (i : Site L) (hi : i ∈ T) :
    ∑ l ∈ T ∪ G, cross ψ i l ≤ a := by
  have hf := sum_le_sum (he i hi)
  rw [sum_const,hg,nsmul_eq_mul] at hf
  rw [sum_union hd]
  exact (add_le_add (h i hi) hf).trans hc

theorem Plan.control (H : Plan ψ δ U V n b k r c) (hj : j ≤ k)
    (hs : S ∈ records b j o) (hv : ∀ x ∈ S, V x) :
    (samples U S).card = n*2^j ∧ Row ψ (samples U S) (r j) := by
  induction j generalizing o S with
  | zero =>
    simp only [records,mem_singleton] at hs
    subst S
    have ho := hv o (mem_singleton_self _)
    simpa [samples,Row] using And.intro (H.size o ho) (H.initial o ho)
  | succ j ih =>
    obtain ⟨u,v,A,B,_,_,hn,ha,hc,rfl⟩ := branches hs
    have hu := fun x hx => hv x (mem_union_left B hx)
    have hw := fun x hx => hv x (mem_union_right A hx)
    obtain ⟨h₁,hr₁⟩ := ih (by omega) ha hu
    obtain ⟨h₂,hr₂⟩ := ih (by omega) hc hw
    obtain ⟨hd,h₃⟩ := H.separated hj hu hw (apart ha hc hn)
    have h₄ := (H.separated hj hw hu (fun y hy x hx => (apart ha hc hn x hx y hy).symm)).2
    rw [show samples U (A ∪ B) = samples U A ∪ samples U B by simp [samples,union_biUnion]]
    refine ⟨?_,?_⟩
    · rw [card_union_of_disjoint hd,h₁,h₂,pow_succ,mul_two,mul_add]
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact add_rows hr₁ h₂ h₃ hd (H.cost j hj) i hi
    rw [union_comm]
    exact add_rows hr₂ h₁ h₄ hd.symm (H.cost j hj) i hi

theorem Plan.sparse (H : Plan ψ δ U V n b k r c) (hj : j ≤ k)
    (hs : S ∈ records b j o) (hv : ∀ x ∈ S, V x) :
    Sparse ψ δ (samples U S) := by
  refine ⟨?_,fun i hi => ((H.control hj hs hv).2 i hi).trans (H.total _ hj)⟩
  intro i hi
  obtain ⟨x,hx,h⟩ := samples_iff.mp hi
  exact H.magnet x (hv _ hx) i h

end XY.Square.Tile
