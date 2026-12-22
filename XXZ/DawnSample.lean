module

public import XXZ.DawnChart

/-!
# Sampling disjoint fine cells along the same component
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dawn

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Ice Sleet Walls Region

variable [NeZero N] {ho : 2 ∣ L+3}
  {u : Story L N} {v : Film L N} {p q r : Layout L N}

variable {b : Layout L N} {B : Chart b p J} {l : ℕ}

omit [Fintype J] in
theorem Samples.grow (hs : Samples B l) (h : Split p q) (d : Split q r) :
    Samples (B.grow h d) (2*l) := by
  constructor
  · intro i k hk
    have hu := (hk.1 false).2
    have hv := (hk.1 true).2
    simp only [Chart.grow,card_union_of_disjoint (hs.apart hu hv hk.2),hs.card hu,hs.card hv,two_mul]
  · intro i j k k' hi hj hn
    have ho (e f : Bool) := hs.apart (hi.1 e).2 (hj.1 f).2
      (fun he => hn ((hi.1 e).1.inherit (hj.1 f).1 he))
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨ho false false,ho false true⟩,
      disjoint_union_right.mpr ⟨ho true false,ho true true⟩⟩
  intro u a i hi
  obtain ⟨j,k,hj,hk,hn,js,ks⟩ := branches h d hi
  obtain ⟨x,hx⟩ := hj.place
  obtain ⟨y,hy⟩ := hk.place
  obtain ⟨α,ha,hu⟩ := hs.select _ _ _ js
  obtain ⟨β,hb,hv⟩ := hs.select _ _ _ ks
  let f : Bool → Place × J := fun z => if z then (y,β) else (x,α)
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · rintro (_|_) <;> simp only [face,f,Bool.false_eq_true,ite_false,ite_true,hx,hy]
    · exact ⟨hj,ha⟩
    exact ⟨hk,hb⟩
  · simpa only [face,f,Bool.false_eq_true,ite_false,ite_true,hx,hy] using hn
  simp only [Chart.grow,face,f,Bool.false_eq_true,ite_false,ite_true,hx,hy,mem_union]
  exact fun z he => he.elim (hu z) (hv z)

end XY.Square.Dawn
