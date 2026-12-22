module

public import XXZ.TideVector

/-!
# Two well-separated positions cannot share a small cell
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tide

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Region Ice Sleet Dawn Reef Brook Ridge Walls Disk Bank Cape Shore Coil
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {α : Type} {d : ℝ} {k j : ℕ} {r : Layout L N}

def Wide (L N n B : ℕ) := 4*(n*B) ≤ N ∧ 4*B ≤ L+3

omit [NeZero N] in
theorem Wide.mono (h : Wide L N n B) (hR : R ≤ B) : Wide L N n R :=
  ⟨le_trans (by gcongr) h.1,le_trans (by gcongr) h.2⟩

theorem same_small (p : Facet.Partition N) {s : ℕ} (hs : 4*s ≤ N) (hp : p.width ≤ s)
    {a : ℤ} {x : Fin N} (h : index p x = index p (slide x a))
    (ha : |a| ≤ 2*s) : |a| < p.width := by
  obtain ⟨b,hb,hx⟩ := same_window h
  have ht : |b-a| < N := (abs_sub ..).trans_lt (by omega)
  rwa [← slide_inj hx ht]

theorem apart (hp : Sleet.Fits p n R) (hw : Wide L N n B) (hR : R ≤ B)
    {v : V} (hs : box n (2*B) v) (ht : hits n R v) (z : Mark L N) :
    loc p z ≠ loc p (shift z v) := by
  intro he
  obtain ⟨ht',he'⟩ := Prod.mk.inj he
  obtain ⟨hx,hy⟩ := Prod.mk.inj he'
  obtain ⟨d,hd⟩ := ht
  apply not_lt.mpr hd
  rcases d with _|(_|_)
  · have hh := same_small p.t hw.1 (by rw [hp.time];gcongr)
      (x:=z.1) (a:=v none) ht' (by simpa [normBound,rate,mul_left_comm] using hs none)
    simpa [normBound,rate,hp.time] using hh
  · have hh := same_small p.x hw.2 (hp.x.trans_le hR)
      (x:=z.2.1) (a:=v (some false)) hx (by simpa [normBound,rate] using hs (some false))
    simpa [normBound,rate,hp.x] using hh
  have hh := same_small p.y hw.2 (hp.y.trans_le hR)
    (x:=z.2.2) (a:=v (some true)) hy (by simpa [normBound,rate] using hs (some true))
  simpa [normBound,rate,hp.y] using hh

end XY.Square.Tide
