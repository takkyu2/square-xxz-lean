module

public import XXZ.BuoyRatio

/-!
# Reduction to one time band in separated spatial cells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Buoy

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable [NeZero H] [NeZero z]

def Single (h : p.t.width=z*H) (M : Board L N) (a c : ℝ) :=
  ∀ (S : Finset p.Blocks), Dawn.free p S → ∀ (w : Fin z)
    (E : Story L N → Prop) (I : Finset M.p.Blocks)
    (T : ∀ u : Story L N, Finset (Brook.Loop u))
    (Y : ∀ v : Story L N, Finset (Finset (Brook.Loop v))),
    (∀ u, E u → Sail.Room M u (T u) I) →
    (∀ u, E u → ∀ v T', Possible M u (T u) v T' → T' ∈ Y v) →
    event (fun u => M.weight u * Real.exp
      (a*M.d*(choices h M c u (pool M u (T u) I) S w).card)) E ≤
      ∑ v, M.weight v * (Y v).card

theorem rebate (hp : Sleet.Fits p M.n B) (hb : 2 ≤ B)
    (ha : 0 < a) (hr : Single h M a c) :
    Keel.Rebate M (Moor.charge h M B c) (shrink B z a) := by
  obtain ⟨f,hf⟩ := paint p univ
  intro E I T Y he hy
  exact averaged (I:=Hue × Fin z) M.hw
    (fun k u => a*M.d*(allot h M c u (pool M u (T u) I) f k).card)
    _ (fun u => ratio hp hb h f ha c u _)
    (fun k => hr _ (separated hf k.1) k.2 E I T Y he hy)

end XY.Square.Buoy
