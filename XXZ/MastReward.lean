module

public import XXZ.MastTrip

/-!
# Lower bound per outer block from its first passage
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

theorem value_le (h : Raid M A u T) (hp : D.Passage a) (ha : 0 ≤ a)
    (hi : i ∈ A) :
    a*M.R ≤ (∑ z ∈ region M i, D.F u (pool M u T (field M A)) z) +
      a*D.R*(spots D u i).card := by
  obtain ⟨l,hl,z,hz,he,k,hr⟩ := h.cover i hi
  have ht : loopAt u z ∈ T := he.symm ▸ hl
  have hr' : 0 < M.R := M.scene.pos.trans_le D.order
  obtain ⟨j,hj⟩ := D.divides
  rw [Nat.mul_comm] at hj
  have hs := Tide.reward D.fit (b:=j) (by rw [← hj]; exact D.wide)
    (hj ▸ hr) (D.nn u (pool M u T (field M A))) (spots D u i)
    (show 0 ≤ a*D.R by positivity) (cross_step hi hz ht hr h hp)
  have ht' := hr.ceiling D.wide (NeZero.pos M.n) hr' (D.nn u (pool M u T (field M A)))
    (region M i) (fun k hk => mem_filter.mpr ⟨mem_univ _,by rw [← hz];exact hr.local M.scale hk.le⟩)
  rw [hj,Nat.cast_mul]
  linarith only [hs.trans ht']

end XY.Square.Mast
