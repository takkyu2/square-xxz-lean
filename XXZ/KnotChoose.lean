module

public import XXZ.KnotBoundary

/-!
# Choosing local histories with prescribed boundaries
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Knot

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel Spool

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {B H z : ℕ} [NeZero H] {h : p.t.width=z*H} {w : Fin z}
  {j k : p.Blocks} {A : Finset p.Blocks} {e : Edge L} {x y : Site L}
  {r l : ℕ} {φ ψ : Film L N}

abbrev Paint (p : Layout L N) := p.Blocks → ℕ → Config (Site L)

structure Fits (B : ℕ) (h : p.t.width=z*H) (A : Finset p.Blocks) (w : Fin z)
    (φ : Film L N) (v : Story L N) (C : Paint p) : Prop where
  lower : ∀ j ∈ A, C j 0 = frames (Loft.area p j B) (Reel.clock h j w) φ 0
  upper : ∀ j ∈ A, C j (2*H) = frames (Loft.area p j B) (Reel.clock h j w) φ (2*H)
  rules : ∀ j ∈ A, track (fun _ => True) (part (Loft.area p j B) v (Reel.clock h j w)) (2*H) (C j)

theorem Patch.choose (d : Patch B h A w u v) (hv : Crown.Valid (Region.turns u) φ) :
    ∃ C, Fits B h A w φ v C := by
  have hh (j) (hj : j ∈ A) := (d.same j hj _ _).mp (run_iff.mpr
    (Reel.read (d.src j hj) (clock_succ h j w) hv (Q:=fun _ => True) (fun _ _ _ _ => trivial)))
  unfold chain at hh
  choose! C hc using hh
  exact ⟨C,fun j hj => (hc j hj).1,fun j hj => (hc j hj).2.1,fun j hj => (hc j hj).2.2⟩

end XY.Square.Knot
