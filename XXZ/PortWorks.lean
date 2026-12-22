module

public import XXZ.PortEmpty

/-!
# A quantitative reduction to sparse blocks and a selected-loop estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Port

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks Shore Bay
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {W : Finset M.r.Blocks} {H : Finset M.p.Blocks}
  {f : M.p.Blocks → Bool}

variable {b : ℝ}

def calm (M : Board L N) (C : ℝ) :=
  Rare M.weight M.norm (Ridge.dues Region.Move (2*C+2)) (fun i u => i ∈ M.enlarged u)

theorem controls (h : Feasible M a b c C) :
    Ridge.Control M.weight M.norm (2*C+2) (Region.move M.r) M.r.t.count M.enlarged
      (fun u => M.β*(a*b/4*M.d)*Ridge.extreme M.r.parity u) := by
  intro G
  let Q (u) := Tracks.chunks (Region.move M.r) (M.enlarged u) M.r.t.count = G
  by_cases he : ∃ u, Q u
  · obtain ⟨u,hu⟩ := he
    rw [show G = _ from Eq.symm (show Tracks.chunks (Region.move M.r) (M.enlarged u) M.r.t.count = G from hu)]
    have heq : (M.main u).card = Tracks.mass
        (Tracks.chunks (Region.move M.r) (M.enlarged u) M.r.t.count) :=
      Tracks.chunk_card (move_sym M.r) (Subset.refl _)
    rcases size M (M.enlarged u) with hm|hm
    · have hz : M.main u = ∅ := hm
      rw [← heq,hz,card_empty]
      refine (under M.hw M.total (fun _ => True)).le M.hw (fun _ _ => trivial) ?_
      intro v hv
      have hv' : M.main v = M.main u := congrArg Tracks.footprint hv
      simp [empty (hv'.trans hz)]
    rw [← heq]
    exact (layer_sum (W:=M.main u) h hm).le M.hw
      (fun _ hv => congrArg Tracks.footprint hv.symm) (fun _ _ => le_rfl)
  refine (under M.hw M.total (fun _ => True)).le M.hw (fun _ _ => trivial)
    (fun u hu => (he ⟨u,hu⟩).elim)

theorem works (h : Feasible M a b c C) (hd : calm M C) :
    Ridge.Works (1/2) (1+M.d) M.β (a*b/4*M.d) M.r :=
  ⟨_,M.enlarged,hd,controls h⟩

end XY.Square.Port
