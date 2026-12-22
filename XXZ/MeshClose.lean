module

public import XXZ.MeshControl
public import XXZ.NetworkExtension

/-!
# Local oscillation control on translated pairs of moving sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mesh

open Finset Sources Network

variable {n m N k l r : ℕ} {i j z : Grid N} {a b c C x y : ℝ}
variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p : Parameters} {d : Sources.Regime U p} {J : Sources.Marks d κ} {V W : κ → ℝ}
variable {F G : Network.Point d → ℝ} {q : ι → ℕ}

def Close (d : Regime U p) (x y : Network.Point d) (ε : ℝ) :=
  ∀ (V : Bool → ℝ) (C : ℝ), Network.Bounded d (Network.pair x y) V C →
    (V true - V false)^2 ≤ ε^2 * C / 2

theorem Close.drop {x y : Network.Point d} {ε : ℝ} (hε : 0 ≤ ε)
    (hc : Close d x y ε) (hf : Potential d F 2) : |F x - F y| ≤ ε := by
  apply le_of_sq_le_sq _ hε
  rw [sq_abs]
  exact (hc _ 2 (hf (Network.pair x y))).trans (by linarith)

theorem Close.control {ε : ℝ} (h : Prepared d) (hm : 0 < magnetization p)
    (he : ε^2 ≤ 2) (hh : ∀ i j : κ,
      Close d (fun a => J a i) (fun a => J a j) ε) : Control d J 1 := by
  intro V C hv i j
  let f := fun b : Bool => if b then i else j
  have hu : Network.Bounded d (Network.pair (fun a => J a i) (fun a => J a j)) (V ∘ f) C := by
    have eq : (fun a => J a ∘ f) =
        Network.pair (d:=d) (fun a => J a i) (fun a => J a j) := by
      funext a b
      cases b <;> rfl
    rw [← eq]
    exact hv.pull h hm _
  exact (hh i j _ _ hu).trans (by linarith only [mul_le_mul_of_nonneg_right he hv.nonneg])

def Local (d : Regime U p) (s : ι → ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℕ, 0 < A ∧
    ∀ (x : Network.Point d) (u v : ι → ℤ),
      (∀ᶠ i in (U : Filter ι), (A:ℤ)*|u i| ≤ s i ∧ (A:ℤ)*|v i| ≤ s i) →
      Close d (fun i => x i + project _ (u i,v i)) x ε

def location (d : Regime U p) (x y : ι → ℤ) : Network.Point d :=
  fun i => project _ (x i,y i)

def Scale (d : Regime U p) (s : ι → ℕ) (A : ℕ) (ε : ℝ) :=
  ∀ (x y u v : ι → ℤ),
    (∀ᶠ i in (U : Filter ι), (A:ℤ)*|x i-u i| ≤ s i ∧ (A:ℤ)*|y i-v i| ≤ s i) →
    Close d (location d x y) (location d u v) ε

theorem Local.scale {s : ι → ℕ} (h : Local d s) (hc : 0 < c) :
    ∃ A : ℕ, 0 < A ∧ Scale d s A c := by
  obtain ⟨A,hA,hh⟩ := h c hc
  refine ⟨A,hA,?_⟩
  intro x y u v he
  have ht := hh (location d u v) (fun i => x i-u i) (fun i => y i-v i) he
  simp only [location,← project_add,Prod.mk_add_mk,add_sub_cancel] at ht
  exact ht

end XY.Square.Mesh
