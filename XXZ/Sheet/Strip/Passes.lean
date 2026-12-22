module

public import XXZ.Sheet.Strip.Stack

/-!
# The two multiplications of a strip transfer

The fixed lane widths apply to every physical column of the trial.
Only the first matrix in the product is transposed between the two
passes. The final transpose restores the virtual index order.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Matrix Finset

abbrev VMat (r : ℕ) := Rect r r
abbrev Batch (r n : ℕ) := Fin n → VMat r

def preImage (r n : ℕ) (t p : Rows) :=
  turnRows (n*160) r 7 (fast 52 96 160 (r*n) t p)

def front (r n d : ℕ) (t p : Rows) :=
  wide 160 224 (r*n) d (preImage r n t p)

def output (r n d : ℕ) (u : Slices) (vs : Slices) :=
  let zs := fast 52 160 224 (r*n) (columns 52 r r u) vs.flatten
  shorten 224 96 (r*n) d 100 zs

def restore (r n : ℕ) (xs : Rows) := turnRows (n*96) r 7 xs

def input (r n d : ℕ) (p : Rows) := wide 96 160 (r*n) d p

structure Mid (r n d : ℕ) (p t v : Rows) : Prop where
  length : t.length = r
  repr : ∃ y : Rows, y.length = r ∧ wide 160 224 (r*n) d y = v ∧
    ∀ a : Fin n, plane r n 160 y a = (matrix r r 52 t * plane r n 96 p a)ᵀ

variable {r n d k : ℕ} {p q t v : Rows} {ts vs : Slices}

theorem front_mid (hr : r ≤ 120) (hd : r*n ≤ 2^d) (hl : t.length = r) (hp : p.length = r)
    (hq : input r n d p = q) (hv : front r n d t q = v) :
    Mid r n d p t v := by
  have hv' : (r:ℤ)*((offset 52:ℤ)*offset 96) < offset 160 := by
    have h : (r:ℤ) ≤ 120 := by exact_mod_cast hr
    norm_num [offset]
    omega
  have hu : r * 2^52 < 2^160 := by omega
  have h := fast_matrix (by decide : 0 < 52) (by decide : 0 < 96)
    (by decide : 96 ≤ 160) hd hl hp hu hv' hq rfl
  have hr' : r ≤ 2^7 := by omega
  refine ⟨hl,preImage r n t q, turnRows_length h.1 hr' _,hv,fun a => ?_⟩
  rw [preImage,plane_turn _ h.1 hr',plane_product (by decide) (by decide)
    (by decide) hd hl hp hu hv' hq rfl]

theorem Mid.collect (h : List.Forall₂ (Mid r n d p) ts vs) :
    ∃ ys : Slices, ys.length = ts.length ∧ (∀ y ∈ ys, y.length = r) ∧
      wide 160 224 (r*n) d ys.flatten = vs.flatten ∧
      ∀ (f : ℕ), f < ts.length → ∀ a : Fin n, plane r n 160 (ys[f]?.getD []) a =
        (matrix r r 52 (ts[f]?.getD []) * plane r n 96 p a)ᵀ := by
  induction h with
  | nil => exact ⟨[],rfl,by simp,rfl,by simp⟩
  | @cons t v ts vs ht _ ih =>
    obtain ⟨ys,hy,hl,he,hg⟩ := ih
    obtain ⟨y,hy',hv,hf⟩ := ht.repr
    refine ⟨y::ys,by simp [hy],List.forall_mem_cons.mpr ⟨hy',hl⟩,?_,?_⟩
    · rw [List.flatten_cons,List.flatten_cons]
      simp only [wide,List.map_append] at hv he ⊢
      rw [hv,he]
    · rintro (_|f) hi a
      · exact hf a
      · exact hg f (Nat.lt_of_succ_lt_succ hi) a

end Strip.Lanes

end SquareBand
