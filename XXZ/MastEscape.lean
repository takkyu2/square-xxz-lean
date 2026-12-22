module

public import XXZ.MastRare

/-!
# Separating a bad neighborhood from a long escaping loop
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

open Dock

def quota (s : ℝ) := pairRate (padRate (pairRate s))

theorem quota_nn (hs : 0 ≤ s) : 0 ≤ quota s :=
  pair_nonneg (pad_nonneg (pair_nonneg hs))

theorem clear (hs : 0 ≤ s)
    (ht : Rare M.weight M.norm (quota s) (fault M.m M.e M.G))
    (hd : Rare M.weight M.norm (quota s) (fun i u => i ∈ Shore.stains M.s M.a (M.trouble u))) :
    Rare M.weight M.norm (pairRate s) (fun i u => i ∈ Dike.around M.r (dim M u)) := by
  apply Dock.pad M.hw M.hz (pair_nonneg hs)
  refine (ht.either hd M.hw M.hz (quota_nn hs)).restrict M.hw M.hz
    (by unfold quota pairRate; linarith) ?_
  intro i u h
  rcases mem_union.mp h with h|h
  · exact .inl (mem_filter.mp h).2
  exact .inr h

theorem escape (hs : 0 ≤ s)
    (ht : Rare M.weight M.norm (quota s) (fault M.m M.e M.G))
    (hd : Rare M.weight M.norm (quota s) (fun i u => i ∈ Shore.stains M.s M.a (M.trouble u)))
    (hl : Rare M.weight M.norm (pairRate s) (lost M)) :
    Rare M.weight M.norm s (Dock.escape M) := by
  refine ((clear hs ht hd).either hl M.hw M.hz (pair_nonneg hs)).restrict M.hw M.hz
    (by unfold pairRate; linarith) ?_
  intro i u he
  by_cases h : bright M i u
  · exact .inr ⟨h,fun hc => he ⟨(good h (Dawn.self ..)).1,hc⟩⟩
  exact .inl (not_not.mp h)

end XY.Square.Mast
