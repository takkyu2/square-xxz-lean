module

public import XXZ.WeaveChance
public import XXZ.TileRange

/-!
# Local transport with a fixed polynomial edge cutoff and a uniform parameter neighborhood
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weave

open Finset SwapTail XY.Square.Height XY.Square.Tile

variable {Y : Type} {B C A : Finset Y} {f : Y → ℝ} {r c t D a : ℝ}
  {n m k b d u e w h ℓ N L : ℕ} {p q : Parameters}
variable {ψ : Wave (Site L)} {σ : Config (Site L)} {j : Site L} {T : Finset (Site L)}
  {U : Y → Finset (Site L)} {s : ℕ} {P : Y → Prop} {F G : Finset Y}
variable {V : Point × Point → Finset (Site L)} {x y i l : Point} {X Z : Finset Point}
  {g : Point × Point → ℝ} {R : Point → Finset Point}
variable {J M H v z : ℕ}
variable {y₀ : Site L}
variable {K μ E δ η : ℝ}

def down (n : ℕ) := ((2:ℝ)^n)⁻¹
def multi (z : ℕ) := (2:ℝ)^(z/32)
def baseError (z : ℕ) := down (128*z^10)
def clip (z : ℕ) := down (4*z^10)

theorem down_pos (n : ℕ) : 0 < down n := by unfold down; positivity
theorem down_mono (h : n ≤ m) : down m ≤ down n :=
  inv_anti₀ (by positivity : (0:ℝ) < 2^n) (pow_le_pow_right₀ (by norm_num) h)

theorem squeeze (C : ℝ) (k : ℕ) (h : 0 < m) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^k ≤ (2:ℝ)^(n/m) := by
  filter_upwards [Tile.absorb ((C*2)^m) (k*m)] with n hn
  have hu : n ≤ (n/m+1)*m := (Nat.div_lt_iff_lt_mul h |>.mp (Nat.lt_succ_self _)).le
  apply le_of_pow_le_pow_left₀ h.ne' (by positivity) (n:=m)
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^m by positivity)
  rw [mul_pow,← pow_mul (n:ℝ),mul_right_comm,← mul_pow,← pow_mul (2:ℝ),← pow_add,
    ← Nat.succ_mul]
  exact hn.trans (pow_le_pow_right₀ (by norm_num) hu)

def expense (p : Parameters) := 32*Expansion.B p.1 p.2.1 p.2.2 / p.1

theorem expenses (hp : 0 < p.1) :
    ∀ᶠ q in 𝓝 p, expense q ≤ expense p + 1 := by
  have he : ContinuousAt expense p := by
    unfold expense Expansion.B
    fun_prop (disch := exact hp.ne')
  exact he.tendsto.eventually (ge_mem_nhds (by linarith))

theorem cost_eventual (C : ℝ) :
    ∀ᶠ z : ℕ in atTop, ∀ q : Parameters, 0 < q.1 → expense q ≤ C →
      SwapTail.loss (32*Expansion.B q.1 q.2.1 q.2.2) (512*z^10) ≤ multi z*q.1 := by
  filter_upwards [eventually_ge_atTop 1,squeeze (16*C*513^3*1025) 40 (by decide : 0 < 32)] with z hz he
  intro q hq hC
  have hb := Expansion.B_pos q.1 q.2.1 q.2.2
  have hh := (div_le_iff₀ hq).mp hC
  have hC' : 0 < C := lt_of_lt_of_le (by unfold expense; positivity) hC
  have hv : 1 ≤ (z:ℝ)^10 := one_le_pow₀ (by exact_mod_cast hz)
  rw [SwapTail.loss]
  push_cast
  calc
    _ ≤ 16*(C*q.1)*(513*(z:ℝ)^10)^3*(1025*(z:ℝ)^10) := by
      gcongr <;> linarith
    _ = 16*C*513^3*1025*(z:ℝ)^40*q.1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he hq.le

theorem charge_eventual (C : ℝ) :
    ∀ᶠ z : ℕ in atTop, ∀ q : Parameters, 0 < q.1 → expense q ≤ C →
      SwapTail.charge (32*Expansion.B q.1 q.2.1 q.2.2) q.1 (512*z^10) ≤ baseError z := by
  filter_upwards [eventually_ge_atTop 1,Tile.absorb (4*1025*C*513) 20] with z hz he
  intro q hq hC
  have hb := Expansion.B_pos q.1 q.2.1 q.2.2
  have hh := (div_le_iff₀ hq).mp hC
  have hC' : 0 < C := lt_of_lt_of_le (by unfold expense; positivity) hC
  have hv : 1 ≤ (z:ℝ)^10 := one_le_pow₀ (by exact_mod_cast hz)
  have hu := le_self_pow₀ hz (by decide : (10:ℕ) ≠ 0)
  rw [SwapTail.charge,div_le_iff₀ hq,div_le_iff₀ (by positivity)]
  push_cast
  calc
    _ ≤ 4*(1025*(z:ℝ)^10)*(C*q.1)*(513*(z:ℝ)^10) := by gcongr <;> linarith
    _ = 4*1025*C*513*(z:ℝ)^20*q.1 := by ring
    _ ≤ 2^z*q.1 := mul_le_mul_of_nonneg_right he hq.le
    _ ≤ _ := by
      rw [baseError,down,mul_right_comm _ q.1]
      apply mul_le_mul_of_nonneg_right _ hq.le
      rw [le_inv_mul_iff₀ (by positivity),← pow_add,show (4:ℝ)=2^2 by norm_num,← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem control_eventual (C : ℝ) :
    ∀ᶠ z : ℕ in atTop, ∀ q : Parameters, 0 < q.1 → expense q ≤ C →
      ∀ (L : ℕ) {c E : ℝ} {ψ : Wave (Site L)}, 0 < c → c ≤ 1 →
      FieldGround q.1 q.2.1 q.2.2 c E L ψ → Control ψ (multi z) (baseError z) := by
  filter_upwards [cost_eventual C,charge_eventual C,eventually_ge_atTop 1] with z hc ht hz
  intro q hq hC L c E ψ hh hh' hg
  have h := control hq hh hh' hg (by have : 0 < z := hz; positivity)
    (one_le_pow₀ (by norm_num)) (hc q hq hC)
  exact ⟨h.ample,(down_pos _).le,fun i => (h.step i).mono (ht q hq hC) fun _ g => g⟩

end XY.Square.Weave
