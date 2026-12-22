module

public import XXZ.MastUnion

/-!
# A crossing stays inside the prescribed test on the outer neighborhood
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
variable {T : Finset (Brook.Loop u)} {i : M.r.Blocks} {l : ℕ}

def region (M : Board L N) (i : M.r.Blocks) :=
  univ.filter fun z => Region.Close M.r i (loc M.r z)

def spots (D : Stock M) (u : Story L N) (i : M.r.Blocks) :=
  (D.bad u).filter fun j => Region.Close M.r i (D.up j)

theorem crossing (hi : i ∈ A) (hz : loc M.r z = i) (ht : loopAt u z ∈ T)
    (hr : Run M.n M.R M.r.parity u z l) :
    Ferry.pass M.r.parity u (pool M u T (field M A)) z l := by
  intro k hk
  refine ⟨by rw [visit_loop]; exact ht,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [Shore.inside,(Shore.join M.s M.a).at_mark]
  exact (Dike.around_mem ..).mpr ⟨i,hi,hz ▸ (hr.local M.scale hk).swap⟩

theorem cross_step (hi : i ∈ A) (hz : loc M.r z = i) (ht : loopAt u z ∈ T)
    (hr : Run M.n M.R M.r.parity u z l) (h : Raid M A u T) (hp : D.Passage a)
    (k : ℕ) (hk : k ≤ l) (hn : loc D.q (visit M.r.parity u z k) ∉ spots D u i)
    (j : ℕ) (hj : k+j ≤ l)
    (hs : Run M.n D.R M.r.parity u (visit M.r.parity u z k) j) :
    a*D.R ≤ value M.r.parity u (visit M.r.parity u z k) j (D.F u (pool M u T (field M A))) := by
  refine hp u _ h.room.admissible _ ?_ j hs (subpass (crossing hi hz ht hr) hj)
  intro hh
  apply hn
  exact mem_filter.mpr ⟨hh,by rw [D.atMark,← hz]; exact hr.local M.scale hk⟩

end XY.Square.Mast
