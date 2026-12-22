module

public import XXZ.CordStage

/-!
# A decoder depending only on the output and the marked loops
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

variable [NeZero z] [NeZero H] {b : p.Blocks}
  {F : p.Blocks → Finset (Crew.Ticket L N)} {c : ℝ}

def spotted (M : Board L N) (I : Finset M.p.Blocks) (h : p.t.width=z*H)
    (S : Finset p.Blocks) (w : Fin z) (v : Story L N) (T' : Finset (Brook.Loop v)) :=
  S.filter fun j => ∃ i e, gate h j w i (e,false) ∧ clue M I v T' i e

def remove (h : p.t.width=z*H) (A : Finset p.Blocks) (w : Fin z) (v : Story L N) :
    Story L N :=
  fun i => if ∃ j ∈ A, ∃ m, v i=some m ∧ gate h j w i m then none else v i

def decode (M : Board L N) (I : Finset M.p.Blocks) (h : p.t.width=z*H)
    (S : Finset p.Blocks) (w : Fin z) : Decoder p :=
  fun v T' => let A := spotted M I h S w v T'; (remove h A w v,A)

theorem Stage.read (s : Stage M h u S A w F) (hf : Fill u (A.biUnion F) v)
    (hd : ∀ i e, clue M I v T' i e ↔ link v i e ∧ ¬link u i e) :
    spotted M I h S w v T' = A := by
  ext j
  rw [spotted,mem_filter]
  constructor
  · rintro ⟨hj,i,e,hg,hc⟩
    obtain ⟨hv,hu⟩ := (hd i e).mp hc
    obtain ⟨k,hk,m,he,ha⟩ := s.change hf (i:=i) (fun h => hu (h.trans hv))
    obtain rfl : m = (e,false) := Option.some.inj (he.symm.trans hv)
    rw [unique s.free hj (s.sub hk) hg ha]
    exact hk
  intro hj
  obtain ⟨i,e,hg,ht⟩ := s.new hf hj
  exact ⟨s.sub hj,_,_,hg,(hd i e).mpr ht⟩

end XY.Square.Cord
