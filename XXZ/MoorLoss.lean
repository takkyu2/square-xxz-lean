module

public import XXZ.MoorBound

/-!
# A shortfall requires a failed test at distance at most two
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Moor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}



variable {j : p.Blocks} {T : Times N} {z g H : ℕ} {M : Board L N}

variable [NeZero H] [NeZero z] {h : p.t.width=z*H} {w : Fin z} {l : ℕ}

def fault (h : p.t.width=z*H) (M : Board L N) (c : ℝ) (l : ℕ) (j : p.Blocks) (u : Story L N) :=
  (¬Harbor.light M.mesh c u ∨ ¬Spar.found p l j u) ∨ (shallow h M.e j u ∨ ¬clear h j u)

def pad (p : Layout L N) (P : p.Blocks → Story L N → Prop) (j : p.Blocks) (u : Story L N) :=
  j ∈ Dike.around p (univ.filter (fun i => P i u))

theorem localize {P : p.Blocks → Story L N → Prop} {i : p.Blocks}
    (h : Region.Close p j i) (hh : ¬pad p P j u) : ¬P i u :=
  fun hu => hh ((Dike.around_mem ..).mpr ⟨_,mem_filter.mpr ⟨mem_univ _,hu⟩,h⟩)

theorem paid (hp : Sleet.Fits p M.n B) (hb : 2 ≤ B)
    (hh : 100*M.e < M.m) (he : 3 < M.e*B^2) (hr : 0 < M.e)
    (ht : p.t.width=2*l) (hw : Tide.Wide L N M.n B)
    (hf : Keel.breaks M p B 1 (M.m-19*M.e) (charge h M B c) j u) :
    pad p (pad p (fault h M c l)) j u := by
  obtain ⟨P,_,v,rfl,k,hk,hs,hv⟩ := hf
  by_contra hn
  have ht' := localize (Dawn.self ..) (localize (Dawn.self ..) hn)
  have hl : Harbor.light M.mesh c u := not_not.mp fun h' => ht' (.inl (.inl h'))
  obtain ⟨b,hb',ha⟩ := Spar.anchored hk hw hp (NeZero.pos _) hb ht
    (not_not.mp fun h' => ht' (.inl (.inr h')))
  have hg := localize (hk.local hp hb'.le) hn
  have hu : earned h M u P (Tide.visit M.r.parity u v b) := by
    refine prepare hp hb hh he hr ?_ ?_ ha (hs _ hb'.le).1 (hs _ hb'.le).2
    · exact fun h' => localize (Dawn.self ..) hg (.inr (.inl h'))
    exact fun i hi => not_not.mp fun h' => localize hi hg (.inr (.inr h'))
  rw [one_mul] at hv
  exact not_lt.mpr (support h M B c u P hl hb' hu) hv

end XY.Square.Moor
