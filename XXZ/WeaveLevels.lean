module

public import XXZ.WeaveDepth

/-!
# Simultaneous comparisons indexed by the logarithmic observation distance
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

def level (V : Point × Point → Finset (Site L)) (ψ : Wave (Site L)) (a r : ℝ)
    (N m k M J e : ℕ) (σ : Config (Site L)) :=
  ∀ x ∈ Tile.grid N, ∀ y ∈ Tile.grid N, Range (2^e) x y →
    checked ψ V (row N (2^(e/M)) x ×ˢ Tile.grid m) (row N (2^(e/M)) y ×ˢ Tile.grid m)
      a r (k*2^((e/M)/J)) σ

def levels (V : Point × Point → Finset (Site L)) (ψ : Wave (Site L)) (a r : ℝ)
    (N m k M J : ℕ) (σ : Config (Site L)) :=
  ∀ e ∈ Finset.range (k+1), level V ψ a r N m k M J e σ

theorem fee_pow (hf : fee a c k ≤ (2:ℝ)^v) (u : ℕ) :
    fee a c (k*2^u) ≤ (2:ℝ)^(v+u) := by
  rw [pow_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right hf (by positivity : (0:ℝ) ≤ 2^u))
  unfold fee
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply le_trans (b:= (2:ℝ)^u+8*c*(12*((k:ℝ)*2^u)/a))
  · exact add_le_add_left (one_le_pow₀ (by norm_num)) _
  exact le_of_eq (by ring)

theorem Plot.amplify (hp : Plot V (beds N m) T n s) (h : Scene ψ j T D c n σ)
    (ha : 0 < a) (hk : 0 < k) (hr : Trim N m b R) (hu : 2*b < m*m)
    (hb : 4*(b:ℝ) ≤ r^2*(m*m:ℝ)) (hN : 2^k ≤ N) (hf : fee a c k ≤ (2:ℝ)^v)
    (he : levels V ψ a r N m k M J σ) :
    Amplifies (mark ψ j D σ V) R N M J v k := by
  intro e _ hl t ht hs
  have hd : 2^(e/M) ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.div_le_self e M).trans hl)).trans hN
  apply hs.glue hr hd ht (by positivity)
  intro x y hx hy hw
  obtain ⟨i,hi,l,hl,hb⟩ := hp.rows h ha (show 0 < k*2^((e/M)/J) by positivity)
    hr hu hb hx hy hd (he e (mem_range.mpr (by omega)) x (mem_grid.mpr hx) y (mem_grid.mpr hy) hw)
  exact ⟨i,hi,l,hl,hb.trans (mul_le_mul_of_nonneg_right (fee_pow hf _) (value_pos h.floor.le))⟩

theorem loss_mono (hr : 0 < r) (ha : 2*r ≤ a) (hk : k ≤ d) : loss a r d ≤ loss a r k := by
  have h := lt_of_lt_of_le (by positivity : 0 < 2*r) ha
  have ht : 2*r/a ≤ 1 := (div_le_one h).mpr ha
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_of_le_one (by positivity) ht hk) _) (by norm_num)

def riskBig (a r : ℝ) (N k : ℕ) :=
  (k+1:ℝ)*((N*N:ℝ)*((N*N:ℝ)*loss a r k))

theorem all_levels (hs : ∀ e ≤ k, ∀ x ∈ Tile.grid N, ∀ y ∈ Tile.grid N,
    Range (2^e) x y → Sure ψ (loss a r k)
      (checked ψ V (row N (2^(e/M)) x ×ˢ Tile.grid m) (row N (2^(e/M)) y ×ˢ Tile.grid m)
        a r (k*2^((e/M)/J)))) :
    Sure ψ (riskBig a r N k) (levels V ψ a r N m k M J) := by
  have h (e) (he : e ∈ Finset.range (k+1)) (x) (hx : x ∈ Tile.grid N) (y) (hy : y ∈ Tile.grid N) :
      Sure ψ (loss a r k) (fun σ => Range (2^e) x y →
        checked ψ V (row N (2^(e/M)) x ×ˢ Tile.grid m) (row N (2^(e/M)) y ×ˢ Tile.grid m)
          a r (k*2^((e/M)/J)) σ) := by
    by_cases hr : Range (2^e) x y
    · exact (hs e (Nat.le_of_lt_succ (mem_range.mp he)) x hx y hy hr).mono le_rfl fun _ h _ => h
    intro S hS
    rw [eq_empty_of_forall_notMem (fun i hi => hS i hi fun e => (hr e).elim)]
    simpa [wt] using loss_pos a r k
  have hh := Sure.bunch (Finset.range (k+1)) _ fun e he =>
    Sure.bunch (Tile.grid N) _ fun x hx => Sure.bunch _ _ (h e he x hx)
  simp only [card_range,grid_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hh
  exact hh

end XY.Square.Weave
