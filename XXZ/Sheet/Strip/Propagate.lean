module

public import XXZ.Sheet.Strip.Passes

/-! Soundness of a complete two-pass transfer with one final rounding. -/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Lanes

open Matrix Finset

def tapped (r : ℕ) (ts : Slices) (f : ℕ) := matrix r r 52 (ts[f]?.getD [])

def propagate (r n k : ℕ) (p : Rows) (ts us : Slices) (a : Fin n) :=
  ∑ f : Fin k, tapped r ts f * plane r n 96 p a * (tapped r us f)ᵀ

def fuseTest (r n d : ℕ) (us vs : Slices) (z : Rows) :=
  cuts 224 96 (r*n) d 100 (fast 52 160 224 (r*n) (columns 52 r r us) vs.flatten) z

structure Pass (r n k : ℕ) (p : Rows) (ts us : Slices) (z : Rows) : Prop where
  length : z.length = r
  entry : ∀ a i j, plane r n 96 z a i j = propagate r n k p ts us a i j / 2^100

variable {r n k d : ℕ} {p q z : Rows} {ts us vs ys : Slices}

theorem secondPass (hk : k ≤ 16) (hr : r ≤ 120) (hd : r*n ≤ 2^d)
    (ht : ts.length = k) (hu : us.length = k) (hl : ∀ u ∈ us, u.length = r)
    (hy : List.Forall₂ (Mid r n d p) ts vs) (he : fuseTest r n d us vs z = true)
    (hq : restore r n z = q) : Pass r n k p ts us q := by
  obtain ⟨ys,hy₀,hy₁,hy₂,hy₃⟩ := Mid.collect hy
  have h₀ : ys.length = k := hy₀.trans ht
  have hb : k*r ≤ 1920 := Nat.mul_le_mul hk hr
  have hc : (↑(k*r:ℕ):ℤ) * ((offset 52:ℤ) * offset 160) < offset 224 := by
    have hh : (↑(k*r:ℕ):ℤ) ≤ 1920 := by exact_mod_cast hb
    norm_num [offset]
    omega
  have h₁ : ys.flatten.length = k*r := by rw [stack_length hy₁,h₀]
  have h₂ := RoundedProduct.checked (by decide : 0 < 52) (by decide : 0 < 160)
    (by decide : 160 ≤ 224) hd (columns_length hl 52 r) h₁
    (by omega : k*r*2^52 < 2^224) hc hy₂ (by decide : 0 < 96) (by decide : 100+96 ≤ 224) he
  have hd' : r ≤ 2^7 := by omega
  subst q
  refine ⟨turnRows_length h₂.length hd' _,fun a i j => ?_⟩
  rw [restore,plane_turn _ h₂.length hd',Matrix.transpose_apply,plane_eq,h₂.equal,
    block_product hl hy₁ hu h₀, Matrix.sum_apply,propagate,Matrix.sum_apply]
  congr 1
  refine sum_congr rfl fun f _ => ?_
  have hf := hy₃ f (ht.symm ▸ f.isLt) a
  have hx : (matrix r r 52 (us[f.val]?.getD []) *
        matrix r (r*n) 160 (ys[f.val]?.getD [])) j (address i a) =
      (tapped r us f * plane r n 160 (ys[f.val]?.getD []) a) j i := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    rfl
  rw [hx,hf,← Matrix.transpose_apply (tapped r us f * _),
    Matrix.transpose_mul,Matrix.transpose_transpose]
  rfl

end Strip.Lanes

end SquareBand
