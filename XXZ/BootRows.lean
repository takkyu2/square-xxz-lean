module

public import XXZ.BootWindow

/-!
# Covariance row bounds on both scales of a comparison
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bootstrap

open Finset Matrix Selection Pulse.Iso Three

variable {t K μ h E s r u v C D δ A : ℝ} {L n m N j : ℕ} {ψ : Wave (Site L)}
  {S T U V : Finset (Site L)} {x y : Tile.Point} {q : Box t K μ}

theorem transverse_id (hr : Upper.Plain ψ) (i j : Site L) :
    link ψ i j = Tile.cross ψ i j := by
  simpa only [link,Tile.cross,mul_one,Complex.ofReal_re] using
    (congrArg Complex.re (Upper.W_corr hr Upper.fixed_one i j)).symm

theorem link_le (hr : Upper.Plain ψ) (hu : mass ψ = 1) (i j : Site L) :
    link ψ i j ≤ 1 := by
  rw [link,Upper.skew_corr hr,one_mulVec]
  apply (Complex.re_le_norm _).trans ((Time.bound ..).trans ?_)
  simp only [Upper.skew_mass,hu,Real.sqrt_one,mul_one,le_refl]

variable {d k : ℕ}

def Shape (ψ : Wave (Site L)) (A : ℝ) (d w : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → ∀ x y, Tile.Grid w x → Tile.Grid w y → Tile.apartAt (2^j) x y →
    Tile.cross ψ (Tile.atSite L x) (Tile.atSite L y) ≤ A/(j:ℝ)^d

theorem Shape.restrict (h : Shape ψ A d N) (hm : m ≤ N) : Shape ψ A d m :=
  fun j hj x y hx hy => h j hj x y ⟨hx.1.trans_le hm,hx.2.trans_le hm⟩
    ⟨hy.1.trans_le hm,hy.2.trans_le hm⟩

theorem small_area (hp : (n:ℝ)^d ≤ 2^n) (hn : 0 < n) (hh : n ≤ m) (hw : edge m ≤ L) (i : Site L) :
    ((SwapTail.around (2*2^n) i).card:ℝ)*(n:ℝ)^d ≤ (block L m).card := by
  have hv : 2*(2*2^n)+1 ≤ 2^(n+3) := by rw [pow_add]; have := Tile.binary n; norm_num; omega
  have h₁ := (SwapTail.around_card _ i).trans (Nat.pow_le_pow_left hv 2)
  have h₂ : n^d ≤ 2^n := by exact_mod_cast hp
  have he := Nat.mul_le_mul h₁ h₂
  rw [← pow_mul,← pow_add] at he
  have hu := he.trans ((Nat.pow_le_pow_right (by decide)
    (show (n+3)*2+n ≤ 63*m by omega)).trans (size (by omega) hw))
  exact_mod_cast hu

def spread (C : ℝ) (k n : ℕ) := (C+1)/(n:ℝ)^k

theorem project_from {z : Site L} (hz : z ∈ Tile.patch L m) :
    ∃ x ∈ Tile.grid m, Tile.atSite L x = z := mem_image.mp hz

theorem distant {i j : Site L} (hq : Shape ψ C d N) (hn : 0 < n) (hu : m ≤ N)
    (hi : i ∈ Tile.patch L m) (hj : j ∈ Tile.patch L m)
    (he : j ∉ SwapTail.around (2*2^n) i) : Tile.cross ψ i j ≤ C/(n:ℝ)^d := by
  obtain ⟨x,hx,rfl⟩ := project_from hi
  obtain ⟨y,hy,rfl⟩ := project_from hj
  have lift (z) (hz : z ∈ Tile.grid m) : Tile.Grid N z :=
    ⟨(Tile.mem_grid.mp hz).1.trans_le hu,(Tile.mem_grid.mp hz).2.trans_le hu⟩
  exact hq _ hn _ _ (lift _ hx) (lift _ hy) (Classical.byContradiction fun ha => he (near L ha))

theorem row_set (hr : Upper.Plain ψ) (hu : mass ψ = 1)
    (hq : Shape ψ C (k*2) (pad j)) (hp : (n:ℝ)^(k*2) ≤ 2^n)
    (hc : 0 ≤ C) (hn : 0 < n)
    (hh : n ≤ m) (hm : m ≤ j) (hw : edge j ≤ L) :
    Rows ψ (spread C k n) (Tile.patch L (edge j)) (block L m) := by
  have hl := (smaller hm).trans hw
  have he : (block L m).Nonempty :=
    card_pos.mp (lt_of_lt_of_le (by positivity) (size (by omega) hl))
  refine ⟨he,contained _ hm,?_⟩
  intro i hi
  let U := block L m
  let T := SwapTail.around (2*2^n) i
  have entry (z) (hj : z ∈ U) :
      link ψ i z ≤ (if z ∈ T then (1:ℝ) else 0) + C/(n:ℝ)^(k*2) := by
    split
    · exact (link_le hr hu i z).trans (le_add_of_nonneg_right (by positivity))
    rename_i hj'
    rw [zero_add,transverse_id hr]
    exact distant (L:=L) (i:=i) (j:=z) (n:=n) (m:=edge j)
      (N:=pad j) hq hn (fit j) hi (contained L hm hj) hj'
  apply (sum_le_sum entry).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  have ha : ((U.filter (· ∈ T)).card:ℝ)*(n:ℝ)^(k*2) ≤ U.card :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (show U.filter (· ∈ T) ⊆ T from
       fun _ hh => (mem_filter.mp hh).2))) (by positivity)).trans (small_area hp hn hh hl i)
  change ((U.filter (· ∈ T)).card:ℝ) + U.card * (C/(n:ℝ)^(k*2)) ≤ U.card * _
  rw [spread,div_pow,← pow_mul]
  field_simp
  nlinarith only [ha,mul_nonneg (Nat.cast_nonneg (α:=ℝ) U.card) (show 0 ≤ C^2+C by positivity)]

end XY.Square.Bootstrap
