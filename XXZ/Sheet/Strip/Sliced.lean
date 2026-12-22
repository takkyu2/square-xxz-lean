module

public import XXZ.Sheet.Strip.Propagate

/-!
# Certifying a transfer on disjoint batches of matrix planes

A plane at label a uses one 96-bit lane in each virtual column. Moving
consecutive lanes to a shorter batch preserves the input and output
matrices on those labels, including the floor division by 2^100. A cover
of the labels thus suffices. The intermediate matrices of an individual
check can be expressions throughout.
-/

@[expose] public section
noncomputable section

namespace SquareBand.Strip.Lanes

open Gram

variable {r n k m s d : ℕ} {p q : Rows} {ts us : Slices}

def crop (r n s m : ℕ) (p : Rows) : Rows :=
  p.map (trim (m*96) (n*96) r 7 (s*96))

theorem crop_length (hp : p.length = r) (n s m : ℕ) :
    (crop r n s m p).length = r := by
  rw [crop, List.length_map, hp]

theorem crop_digit (hr : r ≤ 120) (hm : m ≤ n) (i : Fin r) (t : Fin m)
    (s x : ℕ) :
    digit 96 (trim (m*96) (n*96) r 7 (s*96) x) (i.val*m+t.val) =
      digit 96 x (i.val*n+(s+t.val)) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [digit_bit, digit_bit]
  by_cases hb : b < 96
  · have hz := collect_test (Nat.mul_le_mul_right 96 hm)
      (show 0 < 1 by decide) (show i.val < 2^7 by omega)
      (lane_bound t.isLt hb) (x >>> (s * 96))
    simp only [zero_mul, zero_add] at hz
    have hlt := lane_bound i.isLt (lane_bound t.isLt hb)
    rw [trim, Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow,
      show (i.val*m + t.val) * 96 + b = i.val * (m*96) + (t.val*96+b) by ring,
      mul_comm (m*96) r, decide_eq_true hlt, Bool.true_and, hz, Nat.testBit_shiftRight]
    congr 2
    ring
  · simp [hb]

theorem crop_plane (hr : r ≤ 120) (hp : p.length = r) (h : s + m ≤ n) (a : Fin m) :
    plane r m 96 (crop r n s m p) a = plane r n 96 p ⟨s + a.val, by omega⟩ := by
  ext i j
  have hi : i.val < p.length := by rw [hp]; exact i.isLt
  simp only [plane, Matrix.of_apply, val, scalar, crop, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
    crop_digit hr (show m ≤ n by omega) j a]

theorem Pass.cover (hr : r ≤ 120) (hp : p.length = r) (hq : q.length = r)
    (hc : ∀ a : Fin n, ∃ s m : ℕ, s ≤ a.val ∧ a.val < s+m ∧ s+m ≤ n ∧
      Pass r m k (crop r n s m p) ts us (crop r n s m q)) :
    Pass r n k p ts us q := by
  refine ⟨hq, fun a i j => ?_⟩
  obtain ⟨s,m,hs,ht,hu,h⟩ := hc a
  let t : Fin m := ⟨a.val-s, by omega⟩
  have he : (⟨s + t.val, by have := t.isLt; omega⟩ : Fin n) = a :=
    Fin.ext (by simp [t, Nat.add_sub_of_le hs])
  have H := h.entry t i j
  rw [crop_plane hr hq hu, he, propagate, crop_plane hr hp hu, he] at H
  exact H

def fronts (r n d : ℕ) (p : Rows) (ts : Slices) : Slices :=
  ts.map fun t => front r n d t (input r n d p)

theorem fronts_mid (hr : r ≤ 120) (hd : r*n ≤ 2^d)
    (hp : p.length = r) (hl : ∀ t ∈ ts, t.length = r) :
    List.Forall₂ (Mid r n d p) ts (fronts r n d p ts) := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    rw [List.forall_mem_cons] at hl
    exact .cons (front_mid hr hd hl.1 hp rfl rfl) (ih hl.2)

def fused (r n d : ℕ) (p : Rows) (ts us : Slices) (q : Rows) : Bool :=
  let fs := fronts r n d p ts
  let z := output r n d us fs
  fuseTest r n d us fs z && decide (restore r n z = q)

theorem fused_pass (hk : k ≤ 16) (hr : r ≤ 120) (hd : r*n ≤ 2^d)
    (ht : ts.length = k) (hu : us.length = k) (hp : p.length = r)
    (hl : ∀ t ∈ ts, t.length = r) (hl' : ∀ u ∈ us, u.length = r)
    (hf : fused r n d p ts us q = true) :
    Pass r n k p ts us q := by
  rw [fused, Bool.and_eq_true, decide_eq_true_eq] at hf
  exact secondPass hk hr hd ht hu hl' (fronts_mid hr hd hp hl) hf.1 hf.2

end SquareBand.Strip.Lanes
