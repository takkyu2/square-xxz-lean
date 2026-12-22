module

public import XXZ.BootFinish

/-!
# Taking one endpoint of the neutral transfer back to a single site
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bootstrap

open Finset Matrix Selection Pulse.Iso Three
open scoped ComplexOrder

variable {t K μ h E s r u v C D δ A : ℝ} {L n m N j : ℕ} {ψ : Wave (Site L)}
  {S T U V : Finset (Site L)} {x y : Tile.Point} {q : Box t K μ} {k : ℕ}

theorem probe_cost (h : Data D δ N q) (hs : GoodScale D δ C A k n)
    (hu : (2:ℝ)^(64*n) ≤ u) :
    (ev (probe q u) q.H).re ≤ t*((2:ℝ)^(60*(n+1)))⁻¹ := by
  have hp : 0 < u := (show (0:ℝ) < 2^(64*n) by positivity).trans_le hu
  exact (energy h.pure h.pars.zone hp).trans
    (efficient hs.room h.pars.zone.pos (by have := hs.large; omega) h.pars.hop
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 63*n ≤ 64*n)).trans hu))

theorem restrict_one {w : Wave (Site L)} (hm : m ≤ n)
    (hh : Three.Test ψ w r (Tile.patch L (edge n)) (Tile.patch L (edge n))) :
    ∀ j ∈ block L m, |(br w (Three.flow 0 j *ᵥ ψ)).re| ≤ r :=
  fun j hj => hh 0 (origin _ _ (edge_pos n)) j (contained L hm hj)

theorem Data.single (h : Data D δ N q) (hq : Tile.Quiet q.v δ C (pad N))
    (ha : Shape q.v A (k*2) (pad N))
    (hk : 4 ≤ k) (hc : 0 ≤ A) (hd : 0 < δ) {B : ℝ} (hb : 1 ≤ B) (hB : 2+16*(A+1)^3 ≤ 8*δ*B^2)
    (hn : n+1 ≤ N) (hs : ∀ m, n ≤ m → GoodScale D δ C A k m) (hu : (2:ℝ)^(64*n) ≤ u) :
    8*δ*value q u ≤ (((n+1:ℕ):ℝ)^((k+2)*2))⁻¹ + 2*√(value q u)*(2*B/(n:ℝ)^(k+1)) := by
  have he := hs n le_rfl
  have hp : 0 < n := by have := he.large; omega
  have hz : 0 ≤ u := le_trans (by positivity) hu
  have hg := value_bounds h.pure h.pars.zone hz
  have hv := probe_bound h.pure h.pars.zone hz
  have ht := h.test hq he hn (hv.trans hg.2) (probe_cost h he hu)
  have hv' := (h.rows ha he hc hp (m:=n) le_rfl (Nat.le_succ _) hn).nonempty
  have ho : (0 : Site q.L) ∉ block q.L n := notMem_erase _ _
  have hh := one_point (h.pure.law h.pars.zone) q.real (align q) hv' ho
    (restrict_one (Nat.le_succ n) ht)
  rw [move] at hh
  apply (mul_le_mul_of_nonneg_right h.mag hg.1).trans (hh.trans ?_)
  exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv)
    (by norm_num : (0:ℝ) ≤ 2)) (h.sum hq ha hk hc hd hb hB (by omega : n ≤ N) hs)
    (by positivity) (by positivity))

theorem invert_single {B : ℝ} (hd : 0 < δ) (hn : 0 < n) (hy : 0 ≤ r)
    (hh : 8*δ*r ≤ (((n+1:ℕ):ℝ)^((k+2)*2))⁻¹ + 2*√r*(2*B/(n:ℝ)^(k+1))) :
    r*(n:ℝ)^((k+1)*2) ≤ (δ+B^2)/(4*δ^2) := by
  have hu : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have ha : ((n:ℝ)^((k+1)*2)) ≤ (((n+1:ℕ):ℝ)^((k+2)*2)) := by
    push_cast
    exact (pow_le_pow_right₀ hu (by omega : (k+1)*2 ≤ (k+2)*2)).trans
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _)
  have hz := hh.trans (add_le_add (inv_anti₀ (by positivity) ha) le_rfl)
  have he := mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ (n:ℝ)^((k+1)*2))
  rw [add_mul (R:=ℝ),inv_mul_cancel₀ (by positivity),show (2*√r*(2*B/(n:ℝ)^(k+1)))*(n:ℝ)^((k+1)*2) =
     4*B*√r*(n:ℝ)^(k+1) by rw [pow_mul]; field_simp; ring] at he
  rw [le_div_iff₀ (by positivity)]
  have hv := sq_nonneg (2*δ*√r*(n:ℝ)^(k+1)-B)
  rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hy,← pow_mul] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right he hd.le]

end XY.Square.Bootstrap
