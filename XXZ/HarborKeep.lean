module

public import XXZ.HarborUseful

/-!
# A connected inspection cannot remain outside the original dominant component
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

variable {D : Mask L N} {A : Tags p} {j : p.Blocks} {m e : ℝ}

theorem persistence (hd : weak D) (hm : 2*e < m) (x : Mark L N)
    (ha : Shines m e A j (rub D u)) (hf : Shines m e A j u)
    (hx : atMark (rub D u) x = A (rub D u) j) : atMark u x = A u j := by
  by_contra hn
  have hh := hf.minor _ hn
  have hp : Facet.fraction (p.assignment (rub D u) j) (A (rub D u) j) ≤
      Facet.fraction (p.assignment u j) (atMark u x) := by
    rw [← hx,Facet.fraction,Facet.fraction,share_eq,share_eq]
    apply uniform_le
    intro i
    split
    · rename_i he
      have ht : p.assignment u j i = atMark u x := preserved hd he
      rw [ite_eq_left ht]
    split <;> norm_num
  linarith [ha.large]

variable {b : Layout L N} {M : ℕ}

theorem intercept (H : Deck b t K δ a c M) (hd : weak D) (hm : 2*e < m)
    (hf : Shines m e A j u) {i : b.Blocks} (h : useful A H.R m e j (rub D u) i)
    (x : Mark L N) (hs : Spans b (Region.turns u) (loopAt u x) i)
    (hg : good (H.P i) u) : atMark u x = A u j := by
  obtain ⟨y,hy,hi⟩ := hs.start
  obtain ⟨hr,z,hz,ha⟩ := not_not.mp h.2
  exact (same_record (u:=u) (x:=y) (y:=x) hy).symm.trans
    ((H.join i u D hd hr hg y z hi hz).trans (persistence hd hm z h.1 hf ha))

end XY.Square.Harbor
