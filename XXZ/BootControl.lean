module

public import XXZ.BootBridge

/-!
# Field and size hypotheses for the finite-volume improvement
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

structure Data (D δ : ℝ) (N : ℕ) (q : Box t K μ) : Prop where
  pars : Range D t K μ
  pure : PureField q
  bound : q.h ≤ 1
  mag : 8*δ ≤ (amplitude q.state).re
  floor : 1 ≤ 2^N * q.h
  space : 2*pad N ≤ q.L

variable {k d : ℕ}

structure GoodScale (D δ C A : ℝ) (k n : ℕ) : Prop where
  large : 100 ≤ n
  room : D ≤ (2:ℝ)^n
  small : spread A k n ≤ 1
  fuel : (n:ℝ)^(k*2) ≤ 2^n
  logcost : (n:ℝ)^((k+1)*2) ≤ 2^n
  light : ∀ {L : ℕ} {ψ : Wave (Site L)} {t K μ h E : ℝ},
    Tile.Quiet ψ δ C (pad (n+1)) → 0 < t → |K| ≤ 2*t → 0 < h → h ≤ 1 →
    FieldGround t K μ h E L ψ → 32*Expansion.B t K μ ≤ D*t →
    pad (n+1) ≤ L → Tile.Light ψ t K μ h E ((k+2)*2) (n+1)

theorem good_scales (hk : 4 ≤ k) (A : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, GoodScale D δ C A k n := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  have hp := (tendsto_pow_atTop (by omega : k ≠ 0) (α:=ℝ)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 100,ht.eventually (eventually_ge_atTop D),
      hp.eventually (eventually_ge_atTop (A+1)),Tile.absorb 1 (k*2),Tile.absorb 1 ((k+1)*2),
      (tendsto_add_atTop_nat 1).eventually (Tile.light_scales ((k+2)*2) hd hd' hc D)]
    with n hn hD hC hf ha hh
  rw [one_mul] at ha hf
  have hn' : 0 < n := by omega
  exact ⟨hn,hD,(div_le_one (by positivity)).mpr hC,hf,ha,hh⟩

theorem Data.fits (h : Data D δ N q) (hn : n ≤ N) : pad n ≤ q.L :=
  le_trans (pad_mono hn) (by have := h.space; omega)

theorem Data.window (h : Data D δ N q) (hn : n ≤ N) : edge n ≤ q.L :=
  (fit n).trans (h.fits hn)

theorem Data.rows (h : Data D δ N q) (hq : Shape q.v A (k*2) (pad N))
    (hs : GoodScale D δ C A k n) (hc : 0 ≤ A) (hn : 0 < n) (hk : n ≤ m) (hm : m ≤ n+1) (hu : n+1 ≤ N) :
    Rows q.v (spread A k n) (Tile.patch q.L (edge (n+1))) (block q.L m) :=
  row_set q.real q.unit (hq.restrict (pad_mono hu)) hs.fuel hc hn hk hm (h.window hu)

theorem lift_test {w : Wave (Site L)}
    (ht : ∀ x y, Tile.Grid (2^(32*m)) x → Tile.Grid (2^(32*m)) y →
      ‖br w (SwapTail.current (Tile.atSite L x) (Tile.atSite L y) *ᵥ ψ)‖ ≤ ((m:ℝ)^d)⁻¹) :
    Three.Test ψ w ((m:ℝ)^d)⁻¹ (Tile.patch L (edge m)) (Tile.patch L (edge m)) := by
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := project_from hi
  obtain ⟨y,hy,rfl⟩ := project_from hj
  exact (Complex.abs_re_le_norm _).trans (ht x y (Tile.mem_grid.mp hx) (Tile.mem_grid.mp hy))

theorem Data.test (h : Data D δ N q) (hq : Tile.Quiet q.v δ C (pad N))
    (hs : GoodScale D δ C A k n) (hn : n+1 ≤ N)
    {w : Wave (Site q.L)} (hm : mass w ≤ 1) (he : (ev w q.H).re ≤ t*((2:ℝ)^(60*(n+1)))⁻¹) :
    Three.Test q.v w (((n+1:ℕ):ℝ)^((k+2)*2))⁻¹ (Tile.patch q.L (edge (n+1))) (Tile.patch q.L (edge (n+1))) := by
  obtain ⟨E,heq,hg⟩ := h.pure
  rw [heq] at he
  have ht := hs.light (hq.restrict (pad_mono hn)) h.pars.zone.pos h.pars.zone.bound
    q.field h.bound hg h.pars.rate (h.fits hn) w hm he
  exact lift_test (m:=n+1) ht

end XY.Square.Bootstrap
