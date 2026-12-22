module

public import XXZ.Sheet.Strip.Select

/-! Recovering the absolute row sum and its matrix estimate. -/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram Finset Matrix

variable {a b n m d x : ℕ} {xs : List ℕ} {c : ℤ}

theorem absForm_eq (ha : 0 < a) (hab : a ≤ b) (hx : x < 2^(b*n))
    (hd : ∀ t < n, digit b x t < 2^a) :
    absForm a b n x = form b n (fun i => |scalar b (offset a) x i|) := by
  have hb : 0 < b := by omega
  have hm : marked a b n x < 2^(b*n) := Nat.and_le_left.trans_lt hx
  have hs : signs a b n x < 2^(b*n) :=
    Nat.and_le_left.trans_lt ((Nat.shiftRight_le _ _).trans_lt hx)
  rw [absForm, raw_encode hb hm, raw_encode hb hs, encode hb hx]
  simp only [form, Finset.mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hj := mem_range.mp hi
  rw [marked_digit ha hab hj hx hd, signs_digit ha hab hj (hd i hj), scalar]
  split
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)), Nat.cast_one]
    ring
  · rename_i h
    rw [abs_of_neg (sub_neg.mpr (by exact_mod_cast lt_of_not_ge h)), Nat.cast_zero]
    ring

theorem form_mod (b n : ℕ) (f : ℕ → ℤ) :
    form b n f ≡ ∑ i ∈ range n, f i [ZMOD (2:ℤ)^b - 1] := by
  have hh : (2:ℤ)^b ≡ 1 [ZMOD (2:ℤ)^b - 1] := by
    symm
    exact Int.modEq_iff_dvd.mpr (dvd_refl _)
  refine Int.ModEq.sum fun i _ => ?_
  simpa only [one_pow, mul_one, pow_mul] using (Int.ModEq.refl (f i)).mul (hh.pow i)

theorem height_eq (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ i < n, digit b x i < 2^a)
    (hh : ∀ i < n, |scalar b (offset a) x i| ≤ c)
    (hc : (n:ℤ)*c < 2^b-1) :
    height a b n x = ∑ i : Fin n, |scalar b (offset a) x i| := by
  have hx : normal b n x < 2^(b*n) := by
    rw [normal, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_lt _ (by positivity)
  have hd' (i : ℕ) (hi : i < n) : digit b (normal b n x) i < 2^a := by
    rw [normal_digit hi]; exact hd i hi
  rw [height, absForm_eq ha hab hx hd', form_mod b n _ |>.eq, Fin.sum_univ_eq_sum_range (fun i => |scalar b (offset a) x i|) n]
  have he : (∑ i ∈ range n, |scalar b (offset a) (normal b n x) i|) =
      ∑ i ∈ range n, |scalar b (offset a) x i| := by
    refine sum_congr rfl fun i hi => ?_
    rw [scalar, normal_digit (mem_range.mp hi), scalar]
  rw [he]
  apply Int.emod_eq_of_lt (sum_nonneg (fun _ _ => abs_nonneg _))
  refine lt_of_le_of_lt ?_ hc
  simpa using sum_le_sum (s := range n) fun i hi => hh i (mem_range.mp hi)

def within (a b n : ℕ) (S : ℤ) (xs : List ℕ) :=
  xs.all fun x => height a b n x ≤ S

def expanded (a b d n : ℕ) (xs : List ℕ) := xs.map (enlarge a b n d)

theorem within_bound {S : ℤ} (hb : 0 < b) (hl : xs.length = m)
    (hh : ∀ i j, |matrix m n b xs i j| ≤ c)
    (hc : (n:ℤ)*c < 2^b-1) (h : within b b n S xs = true) (i : Fin m) :
    ∑ j, |matrix m n b xs i j| ≤ S := by
  have hi : i.val < xs.length := by rw [hl]; exact i.isLt
  have he (j : Fin n) : matrix m n b xs i j = scalar b (offset b) xs[i.val] j := by
    simp [matrix,val,hi]
  have h₁ (j : ℕ) (hj : j < n) : |scalar b (offset b) xs[i.val] j| ≤ c :=
    (he ⟨j,hj⟩) ▸ hh i ⟨j,hj⟩
  have hv := of_decide_eq_true (List.all_eq_true.mp h xs[i.val] (List.getElem_mem _))
  rw [height_eq hb le_rfl (fun _ _ => Nat.mod_lt _ (by positivity)) h₁ hc] at hv
  simpa only [he] using hv

theorem expanded_bound {S : ℤ} (ha : 0 < a) (hab : a ≤ b) (hd : n ≤ 2^d)
    (hl : xs.length = m) (hc : (n:ℤ)*offset a < 2^b-1)
    (h : within a b n S (expanded a b d n xs) = true) (i : Fin m) :
    ∑ j, |matrix m n a xs i j| ≤ S := by
  have hi : i.val < xs.length := by rw [hl]; exact i.isLt
  let x := enlarge a b n d xs[i.val]
  have he (j : Fin n) : matrix m n a xs i j = scalar b (offset a) x j := by
    simp [matrix,val,hi,x,scalar,enlarge_digit hab hd j.isLt]
  have h₁ (j : ℕ) (hj : j < n) : |scalar b (offset a) x j| ≤ offset a :=
    (he ⟨j,hj⟩) ▸ matrix_bound ha xs i ⟨j,hj⟩
  have hv := of_decide_eq_true (List.all_eq_true.mp h x
    (List.mem_map_of_mem (List.getElem_mem hi)))
  have h₂ (j : ℕ) (hj : j < n) : digit b x j < 2^a := by
    rw [show x = _ from rfl, enlarge_digit hab hd hj]
    exact Nat.mod_lt _ (by positivity)
  rw [height_eq ha hab h₂ h₁ hc] at hv
  simpa only [he] using hv

end Strip.Lanes

end SquareBand
