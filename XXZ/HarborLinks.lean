module

public import XXZ.HarborPlan

/-!
# The usable cells witness every missed connection after restoring the bonds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Harbor

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region Dawn

variable [NeZero N] {ho : 2 ∣ L+3}
  {u v : Story L N} {p q r : Layout L N}
  {i : Fin N} {m : Record L} {δ : ℝ} {E F : Story L N → Prop}

variable {b : Layout L N} {B : Chart b p J} {l : ℕ} {x : I → p.Blocks}
  {Y : Story L N → I → Mark L N} {A : Tags p} {m e : ℝ} {M : ℕ}

omit [Fintype J] in
theorem loose_witness (H : Deck b t K δ a c M) (hs : Samples B l)
    (hv : Dawn.Separate p x) (hm : 2*e < m) (hd : 0 < δ)
    (hu : loose A x Y m e δ c u)
    (he : ¬deficit B A H.R m e x l (base (chooseMask H B x Y) u)) :
    Witness t K δ a ((Fintype.card I:ℝ)*l/2) M (base (chooseMask H B x Y) u)
      (chooseMask H B x Y (Region.turns (base (chooseMask H B x Y) u))) (loose A x Y m e δ c) := by
  have hx := presents hs hu
  let k := hx.choose
  have hk : ∀ i, B.ok (x i) (k i) := hx.choose_spec.1
  let D := H.hold (stops B x k)
  have hw := H.weak (stops B x k)
  have hD : chooseMask H B x Y (Region.turns u) = D := dite_eq_left hx
  rw [base,hD] at he ⊢
  rw [turn_eq hw,hD]
  let S := keep B A H.R m e (rub D u) x k
  refine ⟨b.Blocks,S,H.P,keep_card hs hv hk he,
    fun j _ => H.offer _ _ (rub_light hd hu.1),fun i _ j _ => H.apart i j,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hj
    exact H.sub _ (mem_biUnion.mpr ⟨i,hi,(mem_filter.mp hij).1⟩)
  intro v hv hv' j hj hg
  obtain ⟨i,_,hij⟩ := mem_biUnion.mp hj
  obtain ⟨hji,hf⟩ := mem_filter.mp hij
  have ht := hx.choose_spec.2 i j hji
  have hz : Region.turns u = Region.turns v :=
    (turn_eq hw u).symm.trans ((congrArg Region.turns hv).symm.trans (turn_eq hw v))
  rw [← hv] at hf
  rw [hz] at ht
  exact (hv'.2 i).2.2 (intercept H hw hm (hv'.2 i).1 hf _ ht hg)

end XY.Square.Harbor
