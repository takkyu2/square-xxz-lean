module

public import XXZ.HarborDeck

/-!
# The price of a reserve on a selected family of cells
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

variable {M : ℕ} {b : Layout L N}

def Deck.hold (H : Deck b t K δ a c M) (T : Finset b.Blocks) : Mask L N :=
  T.biUnion fun i => used (H.P i)

theorem Deck.weak (H : Deck b t K δ a c M) (T : Finset b.Blocks) :
    Harbor.weak (H.hold T) := by
  intro z hz
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
  exact H.valid i z hi

theorem Deck.budget (H : Deck b t K δ a c M) (T : Finset b.Blocks) :
    fee t K δ (H.hold T) ≤ T.card/2 := by
  rw [fee,Deck.hold,sum_biUnion (show (T:Set b.Blocks).PairwiseDisjoint (fun i => used (H.P i))
      from fun i _ j _ => H.apart i j)]
  refine (sum_le_sum (fun i _ => H.close i)).trans ?_
  simp [div_eq_mul_inv]

theorem Deck.sub (H : Deck b t K δ a c M) (T : Finset b.Blocks) {i : b.Blocks}
    (h : i ∈ T) : used (H.P i) ⊆ H.hold T :=
  fun _ hz => mem_biUnion.mpr ⟨i,h,hz⟩

variable {B : Chart b p J} {l : ℕ} {k : I → J} {x : I → p.Blocks}

def stops (B : Chart b p J) (x : I → p.Blocks) (k : I → J) :=
  univ.biUnion fun i => B.cells (x i) (k i)

omit [Fintype J] in
theorem stop_card (hs : Samples B l) (hv : Dawn.Separate p x)
    (hk : ∀ i, B.ok (x i) (k i)) :
    (stops B x k).card = Fintype.card I*l := by
  have hd : (Set.univ : Set I).PairwiseDisjoint fun i => B.cells (x i) (k i) :=
    fun i _ j _ hn => hs.apart (hk i) (hk j) (hv hn)
  rw [stops,card_biUnion (by simpa only [coe_univ] using hd)]
  simp [hs.card (hk _)]

end XY.Square.Harbor
