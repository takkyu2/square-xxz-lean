module

public import XXZ.CutCount
public import XXZ.CutCost

/-!
# Applying finite covariance budgets to arbitrary radial witnesses
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cut

open Finset XY.Square.Tile SwapTail

variable {n j k m L R : ℕ} {o u v x y z i : Point} {P : Point → Prop} {A B S : Leaves}
  {t K μ h E δ C D : ℝ} {ψ : Wave (Site L)} {U : Point → Finset (Site L)}
  {V : Point → Prop} {r c : ℕ → ℝ}

theorem control_cert (H : Plan ψ δ U V n fan k r c) (hj : j ≤ k)
    (hs : S ∈ cert j o) (hv : ∀ x ∈ S, V x) :
    (samples U S).card = n*2^j ∧ Tile.Row ψ (samples U S) (r j) := by
  induction j generalizing o S with
  | zero =>
    rw [cert] at hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    have ho := hv i (mem_singleton_self _)
    simpa [samples,Tile.Row] using And.intro (H.size i ho) (H.initial i ho)
  | succ j ih =>
    obtain ⟨u,v,A,B,hn,ha,hc,rfl⟩ := split hs
    have hu := fun x hx => hv x (mem_union_left B hx)
    have hw := fun x hx => hv x (mem_union_right A hx)
    obtain ⟨h₁,hr₁⟩ := ih (by omega) ha hu
    obtain ⟨h₂,hr₂⟩ := ih (by omega) hc hw
    obtain ⟨hd,h₃⟩ := H.separated hj hu hw (apart hn ha hc)
    have h₄ := (H.separated hj hw hu (fun y hy x hx => (apart hn ha hc x hx y hy).symm)).2
    rw [show samples U (A ∪ B) = samples U A ∪ samples U B by simp [samples,union_biUnion]]
    refine ⟨?_,?_⟩
    · rw [card_union_of_disjoint hd,h₁,h₂,pow_succ,mul_two,mul_add]
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact add_rows hr₁ h₂ h₃ hd (H.cost j hj) i hi
    rw [union_comm]
    exact add_rows hr₂ h₁ h₄ hd.symm (H.cost j hj) i hi

theorem sparse_cert (H : Plan ψ δ U V n fan k r c) (hj : j ≤ k)
    (hs : S ∈ cert j o) (hv : ∀ x ∈ S, V x) :
    Sparse ψ δ (samples U S) := by
  refine ⟨?_,fun i hi => ((control_cert H hj hs hv).2 i hi).trans (H.total _ hj)⟩
  intro i hi
  obtain ⟨x,hx,h⟩ := samples_iff.mp hi
  exact H.magnet x (hv _ hx) i h


def passable (ψ : Wave (Site L)) (δ : ℝ) (U : Point → Finset (Site L))
    (V : Point → Prop) (σ : Config (Site L)) (i : Point) :=
  V i → Has ψ δ (U i) false σ

theorem one_cert (H : Plan ψ δ U V n fan k r c)
    (ht : 0 < t) (hk : |K| ≤ 2*t) (hh : 0 < h) (hg : FieldGround t K μ h E L ψ)
    (hd : 0 < δ) (hs : S ∈ cert k o) :
    Sure ψ (Real.exp (-((8*δ)^2/24)*↑(n*2^k:ℕ))) (fun σ =>
      ∃ i ∈ S, passable ψ δ U V σ i) := by
  by_cases hv : ∀ i ∈ S, V i
  · have hh' := (sparse_cert H le_rfl hs hv).sure ht hk hh hg hd false
    rw [(control_cert H le_rfl hs hv).1] at hh'
    apply hh'.mono le_rfl
    rintro σ ⟨l,hl,hr⟩
    obtain ⟨i,hi,hl⟩ := samples_iff.mp hl
    exact ⟨i,hi,fun _ => ⟨l,hl,hr⟩⟩
  push Not at hv
  obtain ⟨i,hi,hi'⟩ := hv
  exact (Sure.valid ψ (P:=fun σ => ∃ i ∈ S, passable ψ δ U V σ i)
    (fun _ => ⟨i,hi,fun h => (hi' h).elim⟩)).mono (Real.exp_pos _).le (fun _ h => h)

end XY.Square.Cut
