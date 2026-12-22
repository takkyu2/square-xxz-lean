module

public import XXZ.BootHeat
public import XXZ.BootRows

/-!
# Uniform passage from dyadic heat bounds to a finite patch
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bootstrap

open Finset Matrix Selection Pulse.Iso Three
open scoped ComplexOrder

variable {t K μ h E s r u v C D δ A : ℝ} {L n m N j : ℕ} {ψ : Wave (Site L)}
  {S T U V : Finset (Site L)} {x y : Tile.Point} {q : Box t K μ}

structure Range (D t K μ : ℝ) : Prop where
  zone : Zone t K
  one : 1 ≤ D
  velocity : Near.speed t K μ + 1 ≤ D
  energy : 361+16*Near.magnitude t K μ ≤ D
  cost : 16*Near.magnitude t K μ ≤ D*t
  rate : 32*Expansion.B t K μ ≤ D*t
  hop : 1 ≤ D*t

def Heat (A : ℝ) (q : Box t K μ) :=
  ∀ j : ℕ, 0 < j → value q (2^j) ≤ A / (j:ℝ)^8

theorem range_bridge (hd : Range D t K μ) (hq : PureField q) (hh : q.h ≤ 1)
    (hu : 1 ≤ u) (he : D*u^3 ≤ (2:ℝ)^j) (hw : 2*n ≤ q.L)
    (hx : Tile.Grid n x) (hy : Tile.Grid n y) (ha : Tile.apartAt (2^j) x y) :
    Tile.cross q.v (Tile.atSite q.L x) (Tile.atSite q.L y) ≤ D/u + 6*value q u := by
  have hs : Near.speed t K μ*u^3 + u ≤ ↑(2^j:ℕ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hd.velocity (by positivity : 0 ≤ u^3),
      le_self_pow₀ hu (by decide : (3:ℕ)≠0),he]
  obtain ⟨E,hh',hg⟩ := hq
  have hb := Near.finite_bridge hg (by rwa [abs_of_pos q.field]) q.uniform hu hs
    (off_grid hw hx hy ha)
  rw [← hh'] at hb
  apply (le_abs_self _).trans (hb.trans ?_)
  exact add_le_add (div_le_div_of_nonneg_right hd.energy (by linarith)) le_rfl

theorem shape_bridge (d : ℕ) (D A : ℝ) (hd : 1 ≤ D) (ha : 0 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t K μ} {q : Box t K μ}, Range D t K μ → PureField q →
    q.h ≤ 1 → (∀ j : ℕ, 0 < j → value q (2^j) ≤ A / (j:ℝ)^d) →
    ∀ {n : ℕ}, 2*n ≤ q.L → Shape q.v C d n := by
  obtain ⟨N,hn⟩ := eventually_atTop.1 ((Tile.absorb D d).and (eventually_gt_atTop 0))
  let C := max 1 (max ((8*(N+1:ℝ))^d) ((1+6*A)*16^d))
  refine ⟨C,le_max_left ..,?_⟩
  intro t K μ q hr hq hh hA n hw
  have hi (i j) : Tile.cross q.v i j ≤ 1 := by
    rw [← transverse_id q.real]
    exact link_le q.real q.unit i j
  intro j hj x y hx hy hf
  let k := j/8
  by_cases hk : k < N
  · apply (hi _ _).trans
    rw [le_div_iff₀ (by positivity),one_mul]
    apply le_trans _ (le_trans (le_max_left ..) (le_max_right ..))
    have he : (j:ℝ) ≤ 8*(N+1:ℝ) := by exact_mod_cast (show j ≤ 8*(N+1) by unfold k at hk; omega)
    exact pow_le_pow_left₀ (by positivity) he _
  obtain ⟨he,hp⟩ := hn k (not_lt.mp hk)
  have hl := one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=k)
  have hu : D*(2^k)^3 ≤ (2:ℝ)^j := by
    have hv : D ≤ 2^k :=
      (le_mul_of_one_le_right (by linarith : 0 ≤ D)
        (one_le_pow₀ (by exact_mod_cast hp : (1:ℝ)≤k) (n:=d))).trans he
    apply (mul_le_mul_of_nonneg_right hv (by positivity : (0:ℝ) ≤ (2^k)^3)).trans
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold k; omega)
  apply (range_bridge hr hq hh hl hu hw hx hy hf).trans
  have h₁ : D/2^k ≤ 1/(k:ℝ)^d := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact he
  apply (add_le_add h₁ (mul_le_mul_of_nonneg_left (hA k hp) (by norm_num : (0:ℝ) ≤ 6))).trans
  rw [← mul_div_assoc,← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have h₂ : (j:ℝ) ≤ 16*k := by exact_mod_cast (show j ≤ 16*k by unfold k at *; omega)
  calc
    _ ≤ (1+6*A)*(16*k:ℝ)^d := by gcongr
    _ = (1+6*A)*16^d*(k:ℝ)^d := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (by positivity)

theorem bridge_scale (D A : ℝ) (hd : 1 ≤ D) (ha : 0 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {t K μ} {q : Box t K μ}, Range D t K μ → PureField q →
    q.h ≤ 1 → Heat A q → ∀ {δ}, 8*δ ≤ (amplitude q.state).re →
    ∀ {n : ℕ}, 2*n ≤ q.L → Tile.Quiet q.v δ C n := by
  obtain ⟨C,hC,hc⟩ := shape_bridge 8 D A hd ha
  refine ⟨C,hC,?_⟩
  intro t K μ q hr hq hh hA δ hδ n hw
  refine ⟨fun i => hδ.trans_eq (align q i).symm,?_,hc hr hq hh hA hw⟩
  intro i
  rw [← transverse_id q.real]
  exact link_le q.real q.unit i i

end XY.Square.Bootstrap
