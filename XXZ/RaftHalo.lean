module

public import XXZ.RaftCrowd

/-!
# Testing both failure modes throughout the neighboring cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Raft

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Disk Port Kite Quay Tide Sail Keel
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {M : Board L N} {m e x y : ℝ} {h : Split p q}
  {P : p.Blocks → Story L N → Prop} {Q : q.Blocks → Story L N → Prop}

variable {l : ℕ} {F : Story L N → (Mark L N → Prop) → Mark L N → ℝ}

variable {H G A b : ℝ} {o : ℕ} {D : Tower k p q}

def affected (D : Tower k p q) (P : p.Blocks → Story L N → Prop) (a : ℝ) (o : ℕ)
    (u : Story L N) :=
  Dike.around q (univ.filter (fun i => lag D a i u ∨ many D P o i u))

theorem halo (D : Tower k p q) (hp : Sleet.Fits p M.n B) (hb : 0 < B)
    (hg : 4 ≤ G) (hh : band M B k a (100*G)) (h : Rare M.weight M.norm H P)
    (hc : 16*(8:ℝ)^k ≤ H) (ho : 100*G+1 ≤ H/2*o) :
    Rare M.weight M.norm G (fun i u => i ∈ affected D P a o u) := by
  apply Dock.pad M.hw M.hz (by linarith)
  have ht := (lag_rare D hp hb hh (by linarith)).either (crowd D h hc ho)
    M.hw M.hz (by linarith)
  exact ht.restrict M.hw M.hz
    (by unfold Dock.padRate; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
    (fun _ _ hi => (mem_filter.mp hi).2)

theorem unaffected {i j : q.Blocks} (h : i ∉ affected D P a o u)
    (hc : Region.Close q i j) :
    ¬lag D a j u ∧ ¬many D P o j u := by
  have hn : ¬(lag D a j u ∨ many D P o j u) :=
    fun he => h ((Dike.around_mem ..).mpr ⟨_,mem_filter.mpr ⟨mem_univ _,he⟩,hc⟩)
  exact not_or.mp hn

end XY.Square.Raft
