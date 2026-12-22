module

public import XXZ.CapeSum

/-!
# The footprint of winding-size components
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shore

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Tracks
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

variable {s : Tower k p q} {a : Tower j q r} {D W : Finset r.Blocks}
  {b : Brook.Loop u → Bool} {G : r.Blocks → Component u} {f : p.Blocks → Bool}
  {g : q.Blocks → Bool}

omit [Fintype I] in
theorem foot_mem {H : Finset (Finset I)} {x : I} :
    x ∈ Tracks.footprint H ↔ ∃ A ∈ H, x ∈ A := mem_biUnion

omit [Fintype Y] in
theorem sum_foot {m : ℕ} {σ : I → Y → I} {S : Finset I} (h : Tracks.RouteSym σ) (w : I → ℝ)
    (hu : ∀ A, Tracks.Piece σ S A → A.card < m → ∑ i ∈ A, w i = 0) :
    ∑ i ∈ Tracks.footprint (Tracks.chunks σ S m), w i = ∑ i ∈ S, w i := by
  rw [Tracks.footprint,sum_biUnion (Tracks.separate h),Tracks.long_only h S w hu]
  rfl

def bulk (r : Layout L N) (D : Finset r.Blocks) :=
  Tracks.footprint (Tracks.chunks (Region.move r) D r.t.count)

theorem bulk_close {x y : r.Blocks} (hx : x ∈ bulk r D) (hy : y ∈ D)
    (hc : Link r x y) : y ∈ bulk r D := by
  obtain ⟨A,ha,hx⟩ := foot_mem.mp hx
  refine foot_mem.mpr ⟨A,ha,?_⟩
  have hp := (Tracks.in_chunks.mp ha).1
  rcases hc with rfl|⟨d,rfl⟩|⟨d,rfl⟩
  · exact hx
  · exact hp.2.2 _ hx (d,true) hy
  have h := hp.2.2 _ hx (d,false) (by simpa [Region.move] using hy)
  simpa [Region.move] using h

theorem bulk_total {v : Film L N} (hv : Crown.Valid (Region.turns u) v)
    (h : UniformOut r D v) (hs : StillOut r D v) (he : Even r.x.width) :
    ∑ i ∈ bulk r D, parcel ho r v i = N * (2*particle (dye ho (v 0))) := by
  have hu (A : Finset r.Blocks) (ha : Tracks.Piece (Region.move r) D A)
      (hl : A.card < r.t.count) : ∑ i ∈ A, parcel ho r v i = 0 := by
    rw [parcel_sum]
    exact sum_eq_zero fun i _ => short_zero ha h hs he hv hl i
  rw [bulk,sum_foot (move_sym r) _ hu,total_charge h he hv]

end XY.Square.Shore
