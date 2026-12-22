module

public import XXZ.Overlap

/-!
# Legal moves mark a unique edge in the union of the two configurations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Price

open Diag Finset

def transport (e : Edge) := Diag.flip (atI e.1) (atI e.2)

structure Mobile (σ : Config I) (e : Edge) : Prop where
  act : active e.1 e.2
  diff : σ (atI e.1) ≠ σ (atI e.2)
  first : legal (code σ)
  second : legal (code (transport e σ))

variable {σ : Config I} {e : Edge}

theorem transported (e : Edge) (σ : Config I) :
    transport e (transport e σ) = σ := by
  funext i
  simp [transport,Diag.flip]

theorem Mobile.rev (h : Mobile σ e) : Mobile (transport e σ) e := by
  refine ⟨h.act,?_,h.second,by rw [transported]; exact h.first⟩
  simpa [transport,Diag.flip] using Ne.symm h.diff

theorem atI_ne {i j} (hi : P i) (hj : P j) (hne : i ≠ j) : atI i ≠ atI j := by
  intro h
  exact hne (by simpa only [atI_val (smallP hi),atI_val (smallP hj)] using congrArg Fin.val h)

theorem Mobile.outside (h : Mobile σ e) {i} (hi : P i) (hl : i ≠ e.1) (hr : i ≠ e.2) :
    (code (transport e σ)).testBit i = (code σ).testBit i := by
  obtain ⟨p,q,_⟩ := near_props (is_near h.act)
  rw [bitP _ hi,bitP _ hi]
  change σ (Equiv.swap (atI e.1) (atI e.2) (atI i)) = _
  rw [Equiv.swap_apply_of_ne_of_ne (atI_ne hi p hl) (atI_ne hi q hr)]

theorem mark_bit (x : ℕ) (e : Edge) (i : ℕ) :
    (mark x e).testBit i = true ↔ x.testBit i = true ∨ i = e.1 ∨ i = e.2 := by
  simp only [mark,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
  grind

theorem Mobile.union (h : Mobile σ e) :
    mark (code σ) e = code σ ||| code (transport e σ) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,mark_bit,Nat.testBit_or,Bool.or_eq_true]
  obtain ⟨p,q,_⟩ := near_props (is_near h.act)
  have hd := h.diff
  by_cases hp : P i
  · by_cases hi : i = e.1
    · subst i; rw [bitP _ p,bitP _ p]
      simp only [transport,Diag.flip,Equiv.coe_fn_mk,Function.comp_apply,Equiv.swap_apply_left]
      grind
    by_cases hj : i = e.2
    · subst i; rw [bitP _ q,bitP _ q]
      simp only [transport,Diag.flip,Equiv.coe_fn_mk,Function.comp_apply,Equiv.swap_apply_right]
      grind
    rw [h.outside hp hi hj]
    simp [hi,hj]
  · have ha : i ≠ e.1 := fun he => hp (he.symm ▸ p)
    have hb : i ≠ e.2 := fun he => hp (he.symm ▸ q)
    simp [ha,hb,bit,Bool.eq_false_iff.mpr hp]

theorem Mobile.mark_rev (h : Mobile σ e) :
    mark (code (transport e σ)) e = mark (code σ) e := by
  rw [h.rev.union,h.union,transported,Nat.or_comm]

theorem Mobile.unique (h : Mobile σ e) {i j : ℕ} (hn : near i j)
    (hi : (mark (code σ) e).testBit i) (hj : (mark (code σ) e).testBit j) :
    (i,j) = e := by
  obtain ⟨p,q,lt,_⟩ := near_props hn
  have lt' := (near_props (is_near h.act)).2.2.1
  rw [h.union,Nat.testBit_or,Bool.or_eq_true] at hi hj
  have ha := illegal_pair h.first hn
  have hb := illegal_pair h.second hn
  have hu : i = e.1 ∨ i = e.2 := by
    by_contra! ho
    have hx := h.outside p ho.1 ho.2
    grind
  have hv : j = e.1 ∨ j = e.2 := by
    by_contra! ho
    have hx := h.outside q ho.1 ho.2
    grind
  exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem mark_lo (x : ℕ) (e : Edge) : (mark x e).testBit e.1 :=
  (mark_bit _ _ _).mpr (.inr (.inl rfl))

theorem mark_hi (x : ℕ) (e : Edge) : (mark x e).testBit e.2 :=
  (mark_bit _ _ _).mpr (.inr (.inr rfl))

theorem Mobile.mark_inj {f : Edge} (h : Mobile σ e) (ha : active f.1 f.2)
    (he : mark (code σ) e = mark (code σ) f) : f = e := by
  exact h.unique (is_near ha) (by rw [he]; exact mark_lo _ _) (by rw [he]; exact mark_hi _ _)

theorem Mobile.to_hi (h : Mobile σ e) (hl : σ (atI e.1)) :
    mark (code σ) e = code σ ||| 2^e.2 := by
  have hx : (code σ).testBit e.1 := by rw [bitP σ (near_props (is_near h.act)).1,hl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,mark_bit,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
  grind

theorem Mobile.to_lo (h : Mobile σ e) (hr : σ (atI e.2)) :
    mark (code σ) e = code σ ||| 2^e.1 := by
  have hx : (code σ).testBit e.2 := by rw [bitP σ (near_props (is_near h.act)).2.1,hr]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff,mark_bit,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq]
  grind

end XY.Square.Price
