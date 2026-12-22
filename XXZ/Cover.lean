module

public import XXZ.Moves

/-!
# The selected bits cover every admissible move
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Price

open Finset

theorem single_bit {x y a b z i : ℕ} (hz : z.testBit i = false)
    (h : x.testBit i ∧ a.testBit i ∧ y.testBit i = false ∨
         y.testBit i ∧ b.testBit i ∧ x.testBit i = false) : (single x y a b z).testBit i := by
  change (clear (clear (x &&& a) y ||| clear (y &&& b) x) z).testBit i = true
  rw [clear_bit,hz,Nat.testBit_or,clear_bit,clear_bit,Nat.testBit_and,Nat.testBit_and]
  rcases h with ⟨p,q,r⟩|⟨p,q,r⟩ <;> simp [p,q,r]

theorem shifted {x a d i : ℕ} :
    (((x <<< d) &&& (a <<< d)).testBit i = true) ↔
    ∃ k, i = k+d ∧ a.testBit k ∧ x.testBit k := by
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,hx⟩,_,ha⟩
    exact ⟨i-d,by omega,ha,hx⟩
  · rintro ⟨k,rfl,ha,hx⟩
    simp [hx,ha]

theorem moved_bit {x d i : ℕ} (h : x.testBit i) :
    (x <<< d).testBit (i+d) := by
  simp [h]

theorem west_bit {x i : ℕ} :
    (west x).testBit i = true ↔ ∃ k, i = k+1 ∧ H k ∧ x.testBit k := by
  exact shifted (a := 243136462) (d := 1)

theorem below_bit {x i : ℕ} :
    (below x).testBit i = true ↔ ∃ k, i = k+6 ∧ V k ∧ x.testBit k := by
  exact shifted (a := 8126430) (d := 6)

theorem east_bit {x i : ℕ} :
    (east x).testBit i = true ↔ H i ∧ x.testBit (i+1) := by
  change ((x >>> 1) &&& 243136462).testBit i = true ↔ _
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true,add_comm,and_comm]

theorem above_bit {x i : ℕ} :
    (above x).testBit i = true ↔ V i ∧ x.testBit (i+6) := by
  change ((x >>> 6) &&& 8126430).testBit i = true ↔ _
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true,add_comm,and_comm]

variable {σ : Config I} {e : Edge}

theorem marked_of {x i : ℕ} (h : x.testBit i) (e : Edge) : (mark x e).testBit i :=
  (mark_bit _ _ _).mpr (.inl h)

theorem Mobile.other_hi (h : Mobile σ e) {k : ℕ}
    (hn : near k e.2) (hk : (code σ).testBit k) : k = e.1 :=
  congrArg Prod.fst (h.unique hn (marked_of hk _) (mark_hi _ _))

theorem Mobile.other_lo (h : Mobile σ e) {k : ℕ}
    (hn : near e.1 k) (hk : (code σ).testBit k) : k = e.2 :=
  congrArg Prod.snd (h.unique hn (mark_lo _ _) (marked_of hk _))

theorem Mobile.no_more (h : Mobile σ e) {k : ℕ} (hn : near e.2 k)
    (hk : (code σ).testBit k) : False :=
  (near_props (is_near h.act)).2.2.1.ne' (congrArg Prod.fst
    (h.unique hn (mark_hi _ _) (marked_of hk _)))

theorem Mobile.no_less (h : Mobile σ e) {k : ℕ} (hn : near k e.1)
    (hk : (code σ).testBit k) : False :=
  (near_props (is_near h.act)).2.2.1.ne (congrArg Prod.snd
    (h.unique hn (marked_of hk _) (mark_lo _ _)))

set_option maxHeartbeats 1000000 in
theorem Mobile.inc (h : Mobile σ e) (hl : σ (atI e.1)) :
    e.2 ∈ indices (Price.inc (code σ)) := by
  obtain ⟨p,q,_⟩ := near_props (is_near h.act)
  have hx : (code σ).testBit e.1 := by rw [bitP _ p,hl]
  refine mem_filter.mpr ⟨mem_range.mpr (smallP q),single_bit ?_ ?_⟩
  · change (east (code σ) ||| above (code σ)).testBit e.2 = false
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,Nat.testBit_or,Bool.or_eq_true,east_bit,above_bit]
    rintro (⟨h1,hx'⟩|⟨h2,hx'⟩)
    · exact h.no_more (.inl ⟨h1,rfl⟩) hx'
    · exact h.no_more (.inr ⟨h2,rfl⟩) hx'
  · rcases h.act with ⟨a,b⟩|⟨a,b⟩
    · have he : H e.1 := (is_near (i := e.1) (j := e.1+1) (.inl ⟨a,rfl⟩)).resolve_right
        (by rintro ⟨_,h⟩; omega) |>.1
      refine .inl ⟨west_bit.mpr ⟨e.1,b,he,hx⟩,?_,?_⟩
      · rw [b]; exact moved_bit (x := 70906756) (i := e.1) (d := 1) a
      · apply Bool.eq_false_iff.mpr
        intro hv
        obtain ⟨k,hk,hv,hx'⟩ := below_bit.mp hv
        have := h.other_hi (.inr ⟨hv,hk⟩) hx'
        omega
    · have he : V e.1 := (is_near (i := e.1) (j := e.1+6) (.inr ⟨a,rfl⟩)).resolve_left
        (by rintro ⟨_,h⟩; omega) |>.1
      refine .inr ⟨below_bit.mpr ⟨e.1,b,he,hx⟩,?_,?_⟩
      · rw [b]; exact moved_bit (x := 3270540) (i := e.1) (d := 6) a
      · apply Bool.eq_false_iff.mpr
        intro hv
        obtain ⟨k,hk,hv,hx'⟩ := west_bit.mp hv
        have := h.other_hi (.inl ⟨hv,hk⟩) hx'
        omega

theorem Mobile.dec (h : Mobile σ e) (hr : σ (atI e.2)) :
    e.1 ∈ indices (Price.dec (code σ)) := by
  obtain ⟨p,q,_⟩ := near_props (is_near h.act)
  have hx : (code σ).testBit e.2 := by rw [bitP _ q,hr]
  refine mem_filter.mpr ⟨mem_range.mpr (smallP p),single_bit ?_ ?_⟩
  · change (west (code σ) ||| below (code σ)).testBit e.1 = false
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,Nat.testBit_or,Bool.or_eq_true,west_bit,below_bit]
    rintro (⟨k,hk,h1,hx'⟩|⟨k,hk,h2,hx'⟩)
    · exact h.no_less (.inl ⟨h1,hk⟩) hx'
    · exact h.no_less (.inr ⟨h2,hk⟩) hx'
  · rcases h.act with ⟨a,b⟩|⟨a,b⟩
    · have he : H e.1 := (is_near (i := e.1) (j := e.1+1) (.inl ⟨a,rfl⟩)).resolve_right
        (by rintro ⟨_,h⟩; omega) |>.1
      refine .inl ⟨east_bit.mpr ⟨he,by rwa [← b]⟩,a,?_⟩
      apply Bool.eq_false_iff.mpr
      intro hv
      have := h.other_lo (.inr ⟨(above_bit.mp hv).1,rfl⟩) (above_bit.mp hv).2
      omega
    · have he : V e.1 := (is_near (i := e.1) (j := e.1+6) (.inr ⟨a,rfl⟩)).resolve_left
        (by rintro ⟨_,h⟩; omega) |>.1
      refine .inr ⟨above_bit.mpr ⟨he,by rwa [← b]⟩,a,?_⟩
      apply Bool.eq_false_iff.mpr
      intro hv
      have := h.other_lo (.inl ⟨(east_bit.mp hv).1,rfl⟩) (east_bit.mp hv).2
      omega

theorem single_lt {x y a b z : ℕ} (ha : a < 2^30) (hb : b < 2^30) :
    single x y a b z < 2^30 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  change (clear (clear (x &&& a) y ||| clear (y &&& b) x) z).testBit i = false
  have hu : 2^30 ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) hi
  simp [clear_bit,Nat.testBit_lt_two_pow (ha.trans_le hu),Nat.testBit_lt_two_pow (hb.trans_le hu)]

end XY.Square.Price
