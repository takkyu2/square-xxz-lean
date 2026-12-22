module

public import XXZ.NetworkStrong

/-!
# A single voltage witness on arbitrary moving sites by finite consistency
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Network

open Finset Sources

variable {ι κ τ : Type} [Fintype κ] [Fintype τ] {U : Ultrafilter ι}
  {p : Parameters} {d : Regime U p} {J : Marks d κ} {X Y Z D V W : κ → ℝ}
  {a c s t x y r C : ℝ}

abbrev Point (d : Regime U p) := Faint.Pts d.road

def pair (x y : Point d) : Marks d Bool := fun i b => if b then x i else y i

def Potential (d : Regime U p) (F : Point d → ℝ) (C : ℝ) :=
  ∀ {κ : Type} [Fintype κ] (J : Marks d κ), Bounded d J (fun j => F (fun i => J i j)) C

theorem Test.partialWitness (ht : Test p r c) (h : Prepared d) (hm : 0 < magnetization p)
    {x y : Point d} (hl : c*r^2 ≤ signal d (pair x y) r 1) (S : Finset (Point d)) :
    ∃ F : Point d → ℝ, (∀ z, |F z| ≤ 1) ∧ c/2 ≤ F x - F y ∧
      Bounded d (fun i (z : S) => z.val i) (fun z : S => F z.val) 2 := by
  let T := insert x (insert y S)
  let a : T := ⟨x,by simp [T]⟩
  let b : T := ⟨y,by simp [T]⟩
  let f : Bool → T := fun j => if j then a else b
  let J : Marks d T := fun i z => z.val i
  have he : (fun i => J i ∘ f) = pair x y := by
    funext i j
    cases j <;> rfl
  obtain ⟨V,hv,hu,hs⟩ := ht.strong h hm J f (by rwa [he])
  let F := fun z : Point d => if hz : z ∈ T then V ⟨z,hz⟩ else 0
  have hf (z : T) : F z.val = V z := by simp [F,z.property]
  have hh : S ⊆ T := fun z hz => by simp [T,hz]
  let e : S → T := fun z => ⟨z.val,hh z.property⟩
  refine ⟨F,?_,?_,?_⟩
  · intro z
    unfold F
    split
    · exact hu _
    norm_num
  · rw [show F x = V (f true) from hf a,show F y = V (f false) from hf b]
    exact hs
  rw [show (fun z : S => F z.val) = V ∘ e by funext z; exact hf (e z)]
  exact hv.pull h hm e

theorem Test.witness (ht : Test p r c) (h : Prepared d) (hm : 0 < magnetization p)
    {x y : Point d} (hl : c*r^2 ≤ signal d (pair x y) r 1) :
    ∃ F : Point d → ℝ, Potential d F 2 ∧ c/2 ≤ F x - F y := by
  choose F hu hs hf using ht.partialWitness h hm hl
  let u := Ultrafilter.of (atTop (α:=Finset (Point d)))
  have lim (z : Point d) : ∃ t : ℝ, Tendsto (fun S => F S z) u (𝓝 t) := by
    have hx : Set.Icc (-1:ℝ) 1 ∈ u.map (fun S => F S z) := by
      change ∀ᶠ S in (u : Filter (Finset (Point d))), F S z ∈ Set.Icc (-1:ℝ) 1
      exact Eventually.of_forall fun S => abs_le.mp (hu S z)
    obtain ⟨t,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hx
    exact ⟨t,ht⟩
  choose G hg using lim
  refine ⟨G,?_,ge_of_tendsto ((hg x).sub (hg y)) (Eventually.of_forall hs)⟩
  intro κ _ J X hX Y
  let pts := fun j => (fun i => J i j : Point d)
  have h₁ : Tendsto (fun S => reward X Y (F S ∘ pts)) u (𝓝 (reward X Y (G ∘ pts))) :=
    tendsto_finsetSum _ fun j _ => ((hg (pts j)).const_mul _).sub (((hg (pts j)).pow 2).const_mul _)
  apply le_of_tendsto h₁
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop (univ.image pts)] with S hS
  let e : κ → S := fun j => ⟨pts j,hS (mem_image_of_mem _ (mem_univ j))⟩
  exact (hf S).pull h hm e hX Y

end XY.Square.Network
