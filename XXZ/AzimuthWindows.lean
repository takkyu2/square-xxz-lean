module

public import XXZ.AzimuthCurrent

/-!
# Consecutive scales with powers 6 and 10 and unrestricted torus sizes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Azimuth

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud
open Weave
open Strand

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}
variable {S₀ : Op X → Prop} {M : ℕ}

def size (k : ℕ) := sideN k - 3
def mesh (k : ℕ) := down (2*k^10-1)
def step (k : ℕ) := down (k^10/16+1)
def tail (k : ℕ) := down (k^6/16)
def direction (L k : ℕ) := unit (wide L (size k) false) (k^6)

theorem down_le (k : ℕ) : down k ≤ 1 := (down_mono (Nat.zero_le k)).trans_eq (by simp [down])
theorem down_mul (k n : ℕ) : down k * down n = down (k+n) := by
  rw [down,down,down,pow_add,mul_inv]
theorem down_pow (k n : ℕ) : down k ^ n = down (k*n) := by
  rw [down,down,inv_pow,pow_mul]
theorem down_limit : Tendsto down atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).inv_tendsto_atTop

theorem side_limit : Tendsto sideN atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).comp
    (tendsto_pow_atTop (by decide : (10:ℕ) ≠ 0))

theorem size_limit : Tendsto size atTop atTop :=
  tendsto_atTop.2 fun n => (side_limit.eventually (eventually_ge_atTop (n+3))).mono
    fun _ h => by unfold size; omega

theorem size_mono (h : n ≤ m) : size n ≤ size m :=
  Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h 10)) 3

theorem size_eq (hk : 2 ≤ k) : size k + 3 = 2^(k^10) := by
  have h : 2 ≤ k^10 := hk.trans (le_self_pow₀ (by omega) (by decide))
  exact Nat.sub_add_cancel ((by decide : (3:ℕ) ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) h))

theorem site_eq (hk : 2 ≤ k) : pop (Site (size k)) = (2:ℝ)^(2*k^10) := by
  change volume (size k) = _
  rw [volume_eq,show (size k:ℝ)+3 = 2^(k^10) by exact_mod_cast size_eq hk,
    ← pow_mul,mul_comm (k^10)]

theorem mesh_eq (hk : 2 ≤ k) : 2 / pop (Site (size k)) = mesh k := by
  have h : 1 ≤ k^10 := one_le_pow₀ (by omega)
  rw [site_eq hk,mesh,down,show (2:ℝ)^(2*k^10) = 2^(2*k^10-1)*2 by
    rw [← pow_succ]; congr 1; omega]
  field_simp

theorem fits_patch (hk : 2 ≤ k) (hn : n ≤ k) (L : ℕ) (i : Site (size n)) :
    windowMap L (size n) i ∈ Tile.patch L (sideN k) := by
  have hh : size n + 3 ≤ sideN k := (Nat.add_le_add_right (size_mono hn) 3).trans_eq (size_eq hk)
  exact Tile.patch_mem (x:=(i.1.val,i.2.val)) ⟨(ZMod.val_lt i.1).trans_le hh,
    (ZMod.val_lt i.2).trans_le hh⟩

theorem many_wide (hk : 2 ≤ k) (hn : k ≤ n) (hl : size n ≤ L) :
    Many (mesh k) (wide L (size n) false) := by
  refine ⟨Site (size n),inferInstance,inferInstance,windowMap L (size n),false,
    (embed hl).injective,?_,rfl⟩
  rw [mesh_eq (hk.trans hn)]
  exact down_mono (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn _)) 1)

structure Big (k : ℕ) : Prop where
  high : 128 ≤ k
  next : 8*(k+1)^10 ≤ 9*k^10
  thin : 256*(k+1)^6 ≤ k^10

theorem big : ∀ᶠ k in atTop, Big k := by
  filter_upwards [eventually_ge_atTop 128] with k hk
  have hr : 128*((k:ℝ)+1) ≤ 129*k := by exact_mod_cast (show 128*(k+1) ≤ 129*k by omega)
  have hn : 8*(k+1)^10 ≤ 9*k^10 := by
    have h := pow_le_pow_left₀ (by positivity) hr 10
    rw [mul_pow,mul_pow] at h
    have he : 8*((k:ℝ)+1)^10 ≤ 9*k^10 := by linarith only [h,show (0:ℝ) ≤ k^10 by positivity]
    exact_mod_cast he
  refine ⟨hk,hn,?_⟩
  have he : 288 ≤ (k+1)^4 := (by decide : 288 ≤ (129:ℕ)^4).trans (Nat.pow_le_pow_left (by omega) 4)
  have ht := Nat.mul_le_mul_right ((k+1)^6) he
  rw [← pow_add,show (4:ℕ)+6=10 from rfl] at ht
  omega

end XY.Square.Azimuth
