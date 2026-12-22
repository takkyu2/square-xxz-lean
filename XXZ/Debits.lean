module

public import XXZ.Cover
public import XXZ.Tags
public import XXZ.Exhaust

/-!
# The rounded Schur bound and its accounting over edges
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Price

open Finset Diag

attribute [local irreducible] move pos neg f1 f6 g1 g6 box0 box1 box2

theorem ceil_mul (x k : ℕ) : x ≤ (k+1)*((x+k)/(k+1)) := by
  have hr := Nat.mod_lt (x+k) (show 0 < k+1 by omega)
  have hh := Nat.mod_add_div (x+k) (k+1)
  omega

theorem diff_sq (p n : ℕ) :
    ((p : ℝ) - n)^2 = (diff p n : ℝ)^2 := by
  change _ = (((p-n+(n-p) : ℕ) : ℝ))^2
  rcases le_total p n with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    ring
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]

theorem rounded (x : ℕ) : (charge x)^2 ≤ (pay x : ℝ)*back x := by
  unfold charge
  rw [diff_sq]
  let d := diff (pos x) (neg x)
  have he : d^2 ≤ pay x * back x := by
    rw [pow_two]
    exact ceil_mul (d*d) (move x)
  have ht := Nat.cast_le (α := ℝ) |>.mpr he
  rw [Nat.cast_pow,Nat.cast_mul] at ht
  exact ht

def debit (σ : Config I) (e : Edge) : ℕ :=
  if Mobile σ e then
    if σ (atI e.1) then pay (mark (code σ) e) else back (mark (code σ) e)
  else 0

theorem swap_bound {u v : Bool} (h : u ≠ v) {c : ℝ} {a b : ℕ}
    (hr : c^2 ≤ (a : ℝ)*b) :
    c^2 ≤ ((if u then a else b : ℕ) : ℝ) * ((if v then a else b : ℕ) : ℝ) := by
  cases u <;> cases v
  · contradiction
  · rw [mul_comm]; exact hr
  · exact hr
  contradiction

theorem price_pair {σ : Config I} {e : Edge} (h : Mobile σ e) :
    (charge (mark (code σ) e))^2 ≤ (debit σ e : ℝ) * debit (transport e σ) e := by
  have hr := rounded (mark (code σ) e)
  rw [debit,debit,ite_eq_left h,ite_eq_left h.rev,h.mark_rev]
  have ht : transport e σ (atI e.1) = σ (atI e.2) := by
    change σ (Equiv.swap (atI e.1) (atI e.2) (atI e.1)) = _
    rw [Equiv.swap_apply_left]
  rw [ht]
  exact swap_bound h.diff hr

theorem charge_bound {ω : State} (h : HardSquare ω) (r : Bool) {e : Edge} (he : e ∈ edges) :
    value (view ω r) e ≤ mean (view ω r) (fun σ => (debit σ e : ℝ)) := by
  unfold value picked
  apply weighted_le (view_rep h.1 r)
  · intro σ
    exact Nat.cast_nonneg _
  intro σ hd hp hq
  exact price_pair (mobile_of h he hd hp hq)

def forwards (σ : Config I) := edges.filter fun e => Mobile σ e ∧ σ (atI e.1)
def backwards (σ : Config I) := edges.filter fun e => Mobile σ e ∧ σ (atI e.2)

theorem split_debit (σ : Config I) : (∑ e ∈ edges, debit σ e) =
    (∑ e ∈ forwards σ, pay (mark (code σ) e)) + ∑ e ∈ backwards σ, back (mark (code σ) e) := by
  rw [forwards,backwards,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : Mobile σ e
  · cases ha : σ (atI e.1) <;> cases hb : σ (atI e.2)
    · exact (h.diff (ha.trans hb.symm)).elim
    · simp only [debit,h,ha]; simp
    · simp only [debit,h,ha]; simp
    exact (h.diff (ha.trans hb.symm)).elim
  · simp [debit,h]

theorem collect_bound (σ : Config I) (s : Finset Edge) (f : ℕ → ℕ) (i : Edge → ℕ)
    (m : ℕ) (hm : m < 2^30) (hs : ∀ e ∈ s, Mobile σ e ∧ i e ∈ indices m ∧
      mark (code σ) e = code σ ||| 2^(i e)) :
    ∑ e ∈ s, f (mark (code σ) e) ≤ collect f (code σ) 30 m := by
  have ht : s.image i ⊆ indices m := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact (hs e he).2.1
  have hu : Set.InjOn i s := by
    intro a ha b hb he
    exact (hs b hb).1.mark_inj (hs a ha).1.act (by rw [(hs b hb).2.2,(hs a ha).2.2,he])
  rw [collect_sum _ _ _ hm]
  refine le_trans (b := ∑ j ∈ s.image i, f (code σ ||| 2^j)) ?_ (sum_le_sum_of_subset ht)
  rw [sum_image hu]
  exact le_of_eq (sum_congr rfl fun e he => congrArg f (hs e he).2.2)

theorem debit_total (σ : Config I) : ∑ e ∈ edges, debit σ e ≤ total (code σ) := by
  rw [split_debit]
  refine Nat.add_le_add (collect_bound σ (forwards σ) pay Prod.snd (inc (code σ)) ?_ ?_)
    (collect_bound σ (backwards σ) back Prod.fst (dec (code σ)) ?_ ?_)
  · unfold inc; exact single_lt (by decide) (by decide)
  · intro e he
    obtain ⟨_,hm,hx⟩ := mem_filter.mp he
    exact ⟨hm,hm.inc hx,hm.to_hi hx⟩
  · unfold dec; exact single_lt (by decide) (by decide)
  · intro e he
    obtain ⟨_,hm,hx⟩ := mem_filter.mp he
    exact ⟨hm,hm.dec hx,hm.to_lo hx⟩

theorem checked_bound {x : ℕ} (h : legal x) :
    656 * ((total x : ℝ) + inflow x) ≤
      113933264399505 * (41 - (covered x : ℝ)) + 656 * (outflow x : ℝ) := by
  have hh : 656 * (total x + inflow x) ≤
      113933264399505 * (41 - covered x) + 656 * outflow x :=
    Nat.le_of_ble_eq_true (legal_check checked x h)
  have ht := Nat.cast_le (α := ℝ) |>.mpr hh
  push_cast [covered_le h] at ht
  exact ht

end XY.Square.Price
