module

public import XXZ.CordNew

/-!
# Identifying the possible sites of a local insertion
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

variable [NeZero z] [NeZero H] {b : p.Blocks} {q : Fin z}

def gate (h : p.t.width=z*H) (j : p.Blocks) (w : Fin z) (i : Fin N) (m : Record L) :=
  i ∈ run h j (Gale.next w) ∧ Region.Close p j (zone p i m.1.1)

theorem unique (hs : Dawn.free p S) {b' : p.Blocks} (hb : b ∈ S) (hb' : b' ∈ S)
    (ha : gate h b w i m) (ha' : gate h b' q i m) : b=b' :=
  by_contra fun hn => hs b hb b' hb' hn ⟨_,ha.2,ha'.2⟩

theorem blank (hp : Sleet.Fits p M.n B) (hb : 2 ≤ B)
    (d : Moor.Job h M u b w P) (hg : gate h b w i m) :
    u i ≠ some m := by
  intro hu
  have hh := d.seen hp hb
  have ha := d.test.room d.inside hh
  have hn : w ≠ Gale.next w := by
    rw [Gale.next,dite_eq_left ha]
    exact fun he => by have := congrArg Fin.val he; simp at this
  have he := d.test.unique (mem_union_left _ d.inside) (mem_union_right _ hg.1)
    hh ⟨m,hu,hg.2⟩
  exact hn (run_unique d.inside (by rw [he]; exact hg.1))

end XY.Square.Cord
