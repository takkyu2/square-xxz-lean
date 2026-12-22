module

public import XXZ.WickNear

/-!
# Uniform fractions under subdivision and time-band restriction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spool

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn Harbor Gale Port Reef Moor Sail Keel Buoy Crew Cord Reel Knot

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop} {n B : ℕ}


variable {M : Board L N} {B G D z : ℕ} [NeZero G] [NeZero D] [NeZero z]
  {h : p.t.width=z*(G*D)} {w : Fin z} {P : Mark L N → Prop}
  {j k : p.Blocks} {a b : Crew.Ticket L N} {e : Edge L} {x y : Site L}
  {S A : Finset p.Blocks} {F : p.Blocks → Finset (Crew.Ticket L N)}

omit [NeZero N] [NeZero G] [NeZero D] [NeZero z] in
theorem band_of {q : Fin z} {b : Fin (G*D)} {y : Fin z}
    (ha : beat h k q b ∈ run h j y) : q=y := by
  obtain ⟨l,_,he⟩ := mem_image.mp ha
  have hh := (Prod.mk.inj ((slot p.t.size).injective he.symm)).2
  exact (Prod.mk.inj ((slot h).injective hh)).1

omit [NeZero N] [NeZero z] in
theorem pair_bound (w : Fin z) :
    Facet.share (fun q => q=w ∨ q=Gale.next w) ≤ 2/(z:ℝ) := by
  refine (Facet.share_or (fun q => q=w) (fun q => q=Gale.next w)).trans ?_
  have he (a : Fin z) : Facet.share (fun q => q=a) = 1/(z:ℝ) := by
    rw [Facet.share_eq,uniform,sum_eq_single a,Fintype.card_fin]
    · rw [ite_eq_left rfl]
    · intro b _ hn; exact ite_eq_right hn
    simp
  rw [he,he,← add_div,one_add_one_eq_two]

theorem carry {P : Mark L N → Prop} {a : ℝ} (t : Tower n p q)
    (he : ∀ j, Facet.share (fun i => P (p.pos j i)) ≤ a) :
    ∀ j, Facet.share (fun i => P (q.pos j i)) ≤ a := by
  induction t with
  | unit => exact he
  | next f t ih =>
    apply ih
    intro j
    rw [share_eq,Sleet.via f.embed]
    refine (uniform_le ?_).trans_eq (uniform_const a)
    intro b
    simp only [f.pos]
    exact he (f.down j b)

end XY.Square.Spool
