module

public import XXZ.Sheet.Strip.Butterfly

/-!
# Correctness of the blocked transpose

An arbitrary square matrix is padded to the next power of two and
cropped after the transpose. Only the retained entries are used.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Gram Finset

variable {w i j d c q n : ℕ} {xs : List ℕ}

theorem butterfly_entry (w : ℕ) (hl : xs.length = 2^d) (hq : q < c)
    (hi : i < 2^d) (hj : j < 2^d) :
    digit w ((butterfly w d c xs)[i]'(by rwa [butterfly_length hl]))
        (q*2^d+j) = digit w (xs[j]'(by omega)) (q*2^d+i) := by
  induction d generalizing i j q xs c with
  | zero =>
    have hi' : i = 0 := by simpa using hi
    have hj' : j = 0 := by simpa using hj
    subst i j
    rfl
  | succ d ih =>
    let h := 2^d
    let b := fun r => List.zipWith (splitPair (h*w) c r) xs (xs.drop h)
    have hh : xs.length = 2*h := by rw [hl,pow_succ']
    have hb (r : ℕ) : (b r).length = 2^d := block_length hh _ _ _
    have hx : 2^(d+1) = 2*h := pow_succ' _ _
    have h₀ : (butterfly w d (2*c) (b 0)).length = h := butterfly_length (hb 0) _ _
    have hs (r u : ℕ) (hr : r < 2) (hu : u < h) (he : i = r*h+u) :
        (butterfly w (d+1) c xs)[i]'(by rwa [butterfly_length hl]) =
        (butterfly w d (2*c) (b r))[u]'(by rw [butterfly_length (hb r)];exact hu) := by
      have hf : i < (butterfly w d (2*c) (b 0) ++ butterfly w d (2*c) (b 1)).length := by
        rw [List.length_append,h₀,butterfly_length (hb 1)]
        omega
      change (butterfly w d (2*c) (b 0) ++ butterfly w d (2*c) (b 1))[i]'hf = _
      interval_cases r
      · simp only [zero_mul,zero_add] at he
        rw [List.getElem_append_left (by omega : i < (butterfly w d (2*c) (b 0)).length)]
        subst i
        rfl
      · simp only [one_mul] at he
        rw [List.getElem_append_right (by omega : (butterfly w d (2*c) (b 0)).length ≤ i)]
        congr
        omega
    obtain ⟨r,u,hr,hu,he⟩ : ∃ r u : ℕ, r < 2 ∧ u < h ∧ i = r*h+u := by
      by_cases hw : i < h
      · exact ⟨0,i,by decide,hw,by simp⟩
      · exact ⟨1,i-h,by decide,by omega,by rw [one_mul]; omega⟩
    rw [hs r u hr hu he, hx, show q*(2*h)+i = (2*q+r)*h+u by rw [he]; ring]
    by_cases hj' : j < h
    · rw [show q*(2*h)+j = (2*q+0)*2^d+j by unfold h;ring,ih (hb r) (by omega) hu hj']
      unfold b
      rw [List.getElem_zipWith, List.getElem_drop,← show h = 2^d from rfl,
        show (2*q+0)*h+u = q*(2*h)+u by ring, split_lo hq (show u < h from hu)]
    · let k := j-h
      have hk : k < h := by unfold k; omega
      have he' : h+k=j := by unfold k;omega
      rw [show q*(2*h)+j = (2*q+1)*2^d+k by change _ = (2*q+1)*h+k;rw [← he'];ring,
        ih (hb r) (by omega) hu hk]
      unfold b
      rw [List.getElem_zipWith,List.getElem_drop,← show h = 2^d from rfl,
        show (2*q+1)*h+u = q*(2*h)+(h+u) by ring, split_hi hq (show u < h from hu)]
      congr

def turnRows (w n d : ℕ) (xs : List ℕ) :=
  (butterfly w d 1 (xs ++ List.replicate (2^d-n) 0)).take n

theorem turnRows_length (hl : xs.length = n) (hd : n ≤ 2^d) (w : ℕ) :
    (turnRows w n d xs).length = n := by
  have hp : (xs ++ List.replicate (2^d-n) 0).length = 2^d := by simp [hl,hd]
  rw [turnRows,List.length_take,butterfly_length hp,min_eq_left hd]

theorem turnRows_entry (hl : xs.length = n) (hd : n ≤ 2^d) (hi : i < n) (hj : j < n)
    (w : ℕ) :
    digit w ((turnRows w n d xs)[i]?.getD 0) j = digit w (xs[j]?.getD 0) i := by
  have hp : (xs ++ List.replicate (2^d-n) 0).length = 2^d := by simp [hl,hd]
  have hh := butterfly_entry w hp (by decide : 0 < 1) (hi.trans_le hd) (hj.trans_le hd)
  simp only [zero_mul,zero_add,List.getElem_append_left (by omega : j < xs.length)] at hh
  rw [List.getElem?_eq_getElem (by rwa [turnRows_length hl hd]),Option.getD_some,
    List.getElem?_eq_getElem (by omega : j < xs.length),Option.getD_some]
  unfold turnRows
  rw [List.getElem_take]
  exact hh

end Strip.Lanes

end SquareBand
