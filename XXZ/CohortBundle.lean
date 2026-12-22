module

public import XXZ.CohortLookup

/-!
# Parallel coefficient lists with implicit trailing zeros
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Cohort

open Atlas Finset SquareBand.Gram

variable {n m d i j k : ℕ} {a b : Report} {x y : ℝ} {w : World} {D : Index}

abbrev Group := ℕ → Family

def addDigit (k : ℕ) : List ℤ → List Report → List Report
  | [],v => v
  | c::u,[] => monomial k c :: addDigit k u []
  | c::u,r::v => sumR (monomial k c) r :: addDigit k u v

def row (n i : ℕ) (v : List Report) (u : List ℤ) :=
  ∀ t : ℕ, Owns n i (v[t]?.getD blank) ((u[t]?.getD 0:ℤ):ℝ)

theorem nil_row : row n i [] [] := by
  intro t
  simpa only [List.getElem?_nil,Option.getD_none,Int.cast_zero] using (own_nil (n:=n) (i:=i))

theorem addDigit_at (u : List ℤ) (v : List Report) (hk : k < n) (t : ℕ)
    (hr : Owns n i (v[t]?.getD blank) x) :
    Owns n i ((addDigit k u v)[t]?.getD blank)
      ((if k=i then ((u[t]?.getD 0:ℤ):ℝ) else 0) + x) := by
  induction u generalizing t v with
  | nil => simpa [addDigit] using hr
  | cons c u ih =>
    cases t with
    | zero =>
      cases v with
      | nil =>
        have he := (own_digit hk i c).add hr
        simpa [addDigit,blank,sumR,monomial] using he
      | cons r v =>
        simpa [addDigit] using (own_digit hk i c).add hr
    | succ t =>
      cases v with
      | nil => simpa [addDigit] using ih [] t hr
      | cons r v => simpa [addDigit] using ih v t hr

def bundle (f : ℕ → List ℤ) : ℕ → List Report
  | 0 => []
  | k+1 => addDigit k (f k) (bundle f k)

theorem bundle_at (f : ℕ → List ℤ) (hk : k ≤ n) (t : ℕ) :
    Owns n i ((bundle f k)[t]?.getD blank) (if i < k then ((f i)[t]?.getD 0:ℤ) else (0:ℝ)) := by
  induction k with
  | zero => simpa [bundle] using (own_nil (n:=n) (i:=i))
  | succ k ih =>
    have he := addDigit_at (f k) _ (show k < n from hk) t (ih (by omega))
    by_cases hi : k=i
    · subst k
      simpa [bundle] using he
    by_cases hj : i < k
    · simpa [bundle,hi,hj,show i < k+1 from by omega] using he
    simpa [bundle,hi,hj,show ¬ i < k+1 from by omega] using he

theorem bundle_ok (f : ℕ → List ℤ) (hi : i < n) : row n i (bundle f n) (f i) := by
  intro t
  simpa only [ite_eq_left hi] using (bundle_at (i:=i) f (le_refl n) t)

def entrySum (n : ℕ) (B : Book) (D : Index) (s : Script) (X : ℕ) :
    List ℕ → List Report → ℕ → Report
  | Y::l,c::u,j => sumR (single n c B D s X Y j) (entrySum n B D s X l u (Nat.succ j))
  | _,_,_ => blank

theorem entrySum_ok (B D s X l j) {v u} (h : row n i v u) :
    Carries n i D (entrySum n B D s X l v j)
      (fun w => onImages (fun Y => full w (tile X) (tile Y)) l u) := by
  induction l generalizing j v u with
  | nil => exact Eventually.of_forall fun _ => means_blank
  | cons Y l ih =>
    have ht : row n i v.tail u.tail := by
      intro k
      simpa only [List.getElem?_tail,Nat.add_comm] using h (k+1)
    have hl := (single_ok (h 0) B D s X Y j).add (ih (j+1) ht)
    cases v <;> cases u <;>
      simp only [List.getElem?_nil,List.getElem?_cons_zero,Option.getD_none,Option.getD_some,
        Int.cast_zero,zero_mul,zero_add,List.tail_cons,List.tail_nil] at hl
    · exact Eventually.of_forall fun _ => means_blank
    · simp only [single,closed,blank,show ((0:ℤ) == 0) = true by decide,
        show Nat.ble 0 (2^128-1) = true by decide,Bool.true_and,Bool.cond_true,
        entrySum,sumR,Int.zero_add] at hl
      exact hl
    · simp only [onImages,val,List.zip_nil_right,total_nil] at hl ⊢
      exact hl
    · exact hl

def cell (n : ℕ) (B : Book) (D : Index) (s : Script) (F : Group) (a b : Node) (j : ℕ) :=
  entrySum n B D s a.site b.images (bundle (fun k => coefficients a b (F k)) n) j

theorem cell_ok (B D s a b j) {F : Group} (hi : i < n)
    (hb : ∀ c ∈ F i, Atlas.Valid c.mode (b.part c)) :
    Carries n i D (cell n B D s F a b j) (fun w => Atlas.bond (F i) w a b) := by
  filter_upwards [entrySum_ok B D s a.site b.images j
    (bundle_ok (fun k => coefficients a b (F k)) hi)] with w hw
  rw [← coefficients_ok a b hb]
  exact hw

end XY.Square.Dots.Cohort
