module

public import XXZ.CordRead

/-!
# Exact recovery of the original story and the selected cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cord

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {I : Finset M.p.Blocks} {T : Finset (Brook.Loop u)} {T' : Finset (Brook.Loop v)}
  {a b x y : Mark L N} {e : Edge L} {f g : Film L N}
  {R : Mark L N → Mark L N → Prop}

variable [NeZero z] [NeZero H] {b : p.Blocks}
  {F : p.Blocks → Finset (Crew.Ticket L N)} {c : ℝ}

theorem Stage.remove (s : Stage M h u S A w F) (hf : Fill u (A.biUnion F) v) :
    Cord.remove h A w v = u := by
  funext i
  rw [Cord.remove]
  split
  · rename_i hh
    obtain ⟨j,hj,m,hv,hg⟩ := hh
    exact (hf.origin (fun he => s.blank j hj i m hg (he.trans hv))).symm
  rename_i hn
  exact (not_not.mp fun he => hn (s.change hf he)).symm

def made (M : Board L N) (I : Finset M.p.Blocks) (u v : Story L N)
    (T : Finset (Brook.Loop u)) :=
  ∃ R, Trace M u v R ∧
    ∀ i e, link v i e → ¬link u i e → joins M I u R T i e

theorem Stage.undo (s : Stage M h u S A w F) (hf : Fill u (A.biUnion F) v)
    (hm : 100*M.e < M.m) (hh : Sail.Room M u T I) (hp : made M I u v T) :
    ∃ T', Possible M u T v T' ∧ decode M I h S w v T' = (u,A) := by
  obtain ⟨R,hr,hk⟩ := hp
  obtain ⟨T',ht,hs⟩ := hr.send T
  have he := s.read hf (detect hr hm hh hs hk)
  refine ⟨T',ht,?_⟩
  simp only [decode,he,s.remove hf]

end XY.Square.Cord
