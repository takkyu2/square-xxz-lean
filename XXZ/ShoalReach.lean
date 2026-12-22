module

public import XXZ.ShoalAlong

/-!
# A traversal test for an arbitrary collection of shells
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Shoal

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I Y : Type} [Fintype X] [Fintype I] [Fintype Y]
  {w f g : X → ℝ}

open Walls Region Ridge Coil Frost Canal
open scoped Matrix.Norms.L2Operator

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q : Layout L N} {σ τ : Config (Site L)}
  {i : Fin N} {e : Edge L} {x y : Site L} {z z' : Mark L N} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}
  {D : Fin N → Gate L} {Q : Fin N → Site L → ℝ} {H : Fin N → Edge L → ℝ}

variable (ho : 2 ∣ L+3) (u : Story L N) (T : Mark L N → Option Bool)

structure WallsOk (D : Fin N → Gate L) (T : Mark L N → Option Bool) : Prop where
  time : ∀ i x, x ∉ (D i).slots → T (i,x) = T (i+1,x)
  turn : ∀ i e, (e,true) ∉ (D i).cut →
    T (i,e.1) = T (i,tip e) ∧ T (i+1,e.1) = T (i+1,tip e)
  seam : ∀ i e, (e,false) ∉ (D i).cut → ∃ b, T (i,e.1) = some b ∧ T (i,tip e) = some b

theorem admitted (h : WallsOk D T) (i : Fin N) :
    Loose (D i) (u i) (guide ho u T i) (guide ho u T (i+1)) := by
  refine ⟨fun x hx he => along ho u T hx (h.time i x he),?_⟩
  rintro ⟨e,_|_⟩ hi he
  · obtain ⟨b,h₁,h₂⟩ := h.seam i e he
    exact ⟨(prescribed ho u T _ h₁).trans (prescribed ho u T _ h₂).symm,by simp⟩
  have hh := across_pair ho u T hi (h.turn i e he).1 (h.turn i e he).2
  exact ⟨hh.1,fun _ => hh.2⟩

theorem reach (ha : 0 ≤ a) (P : Fin N → Site L → ℝ)
    (hw : WallsOk D T)
    (hl : ∀ i, Linear (D i) ho (Q i) (H i))
    (hz : ∀ i e, (e,true) ∈ (D i).cut → H i e = 0)
    (hq : ∀ i x, δ * Q i x = P i x - P (i+1) x)
    (hh : ∀ i e, H i e = P (i+1) e.1 - P (i+1) (tip e))
    (h : ∀ z b, T z = some b → start ho P z = if b then a else 0) :
    Realized ho D δ u (2*a*(marked u T).card) := by
  have hb := balance ho hl P (fun i => P (i+1)) hq (fun _ _ _ => rfl)
    (fun i e _ => hh i e) u
  refine scored ho hl hz hb (guide ho u T) (admitted ho u T hw) ?_
  have he : Pairs P u (guide ho u T) := by
    intro i e hi hn
    have hm : (e,true) ∉ (D i).cut := fun hi =>
      hn (sub_eq_zero.mp ((hh i e).symm.trans (hz i e hi)))
    exact across_pair ho u T hi (hw.turn i e hm).1 (hw.turn i e hm).2
  rw [integral ho P hq hh u _ he]
  exact crossing ho u T ha _ h

end XY.Square.Shoal
