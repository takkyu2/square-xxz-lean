module

public import XXZ.CordSend

/-!
# Comparing connectivity with the marked joining bonds removed
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cord

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {M : Board L N} {j k l B G H D z : ℕ} {h : p.t.width=z*H}
  {S A : Finset p.Blocks} {w : Fin z} {P : Mark L N → Prop}

variable {I : Finset M.p.Blocks} {T : Finset (Brook.Loop u)} {T' : Finset (Brook.Loop v)}
  {a b x y : Mark L N} {e : Edge L} {f g : Film L N}
  {R : Mark L N → Mark L N → Prop}

def marked (u v : Story L N) (R : Mark L N → Mark L N → Prop)
    (T : Finset (Brook.Loop u)) (T' : Finset (Brook.Loop v)) :=
  ∀ x y, R x y → (loopAt v y ∈ T' ↔ loopAt u x ∈ T)

theorem Trace.old (h : Trace M u v R) (ht : marked u v R T T') (hi : link u i e) :
    touches v T' i e ↔ touches u T i e :=
  or_congr (ht _ _ (h.fixed _ _ hi).1) (ht _ _ (h.fixed _ _ hi).2)

theorem Trace.pull (h : Trace M u v R) (ht : marked u v R T T')
    (hx : R x a) (hy : R y b) (he : same u T x y) :
    same v T' a b := by
  intro f hf
  obtain ⟨g,hg,hc⟩ := h.back f hf.1
  have hu : loose u T g := by
    refine ⟨hg,?_⟩
    intro i e hi hn
    obtain ⟨h₁,h₂⟩ := h.fixed _ _ hi
    have hv := hf.2 i e (h.keep _ _ hi) (fun h' => hn ((h.old ht hi).mp h'))
    exact (hc _ _ h₁).symm.trans (hv.trans (hc _ _ h₂))
  exact (hc _ _ hx).trans ((he g hu).trans (hc _ _ hy).symm)

theorem Trace.push (h : Trace M u v R)
    (hn : ∀ i e, link v i e → ¬link u i e → touches v T' i e)
    (hx : R x a) (hy : R y b) (he : same v T' a b) :
    atMark u x = atMark u y := by
  refine (nodes u).mpr fun f hf => ?_
  obtain ⟨g,hg,hc⟩ := h.out f (Region.forget hf)
  have hv : loose v T' g := by
    refine ⟨hg,?_⟩
    intro i e hi ht
    have hu := not_not.mp (mt (hn i e hi) ht)
    obtain ⟨h₁,h₂⟩ := h.fixed _ _ hu
    exact (hc _ _ h₁).symm.trans (((nodes u).mp (links hu) f hf).trans (hc _ _ h₂))
  exact (hc _ _ hx).trans ((he g hv).trans (hc _ _ hy).symm)

end XY.Square.Cord
