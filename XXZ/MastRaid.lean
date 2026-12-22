module

public import XXZ.MastLost

/-!
# Witness loops compatible with every marked outer block
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mast

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil Tide Port Ferry Sail
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {D : Stock M} {A : Finset M.r.Blocks} {b x y : ℝ}

structure Raid (M : Board L N) (A : Finset M.r.Blocks) (u : Story L N)
    (T : Finset (Brook.Loop u)) : Prop where
  room : Room M u T (field M A)
  size : T.card ≤ A.card
  source : ∀ l ∈ T, ∃ i ∈ A, flight M i u l
  cover : ∀ i ∈ A, ∃ l ∈ T, flight M i u l

def seize (M : Board L N) (A : Finset M.r.Blocks) (u : Story L N) :=
  ∃ T, Raid M A u T

theorem raid (hb : ∀ i ∈ A, bright M i u) {g : Component u → Bool}
    (hp : ∀ i ∈ A, pickedBy M u i g) : seize M A u := by
  choose l hl ht using (fun i : A => (hp i i.property).2)
  refine ⟨univ.image l,⟨fun _ hk => (resident hb hk).1,?_⟩,card_image_le.trans
    (by simp),?_,?_⟩
  · intro x hx k hk he
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,he'⟩ := (resident hb hk).2
    have ha := ht j
    rw [he,he',(hp i hi).1] at ha
    contradiction
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact ⟨j,j.property,hl j⟩
  intro i hi
  exact ⟨l ⟨i,hi⟩,mem_image_of_mem _ (mem_univ _),hl ⟨i,hi⟩⟩

end XY.Square.Mast
