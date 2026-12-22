module

public import XXZ.WeaveBlock

/-!
# Choosing the retained cells and keeping every endpoint cell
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

structure Trim (N m b : ℕ) (R : Point → Finset Point) : Prop where
  sub : ∀ i, Tile.Grid N i → R i ⊆ Tile.grid m
  size : ∀ i, Tile.Grid N i → m*m ≤ (R i).card+2*b

theorem Trim.live (hr : Trim N m b R) (hb : 2*b < m*m) (hi : Tile.Grid N i) :
    (R i).Nonempty := card_pos.mp (by have := hr.size i hi; omega)

structure Stage (V : Point × Point → Finset (Site L)) (ψ : Wave (Site L))
    (a r : ℝ) (N m b k d : ℕ) (x y : Point) (σ : Config (Site L)) : Prop where
  bulk : ∀ i ∈ Tile.grid N, tested ψ V (bed m i) b a r k σ
  left : tested ψ V (bed m x) 1 a r d σ
  right : tested ψ V (bed m y) 1 a r d σ

theorem fee_mono (ha : 0 < a) (hc : 1 ≤ c) (hd : d ≤ k) : fee a c d ≤ fee a c k := by
  have := zero_le_one.trans hc
  unfold fee
  gcongr

theorem Plot.trim (hp : Plot V (beds N m) T n s) (h : Scene ψ j T D c n σ) (ha : 0 < a)
    (hd : 0 < d) (hk : d ≤ k) (hb : b ≤ m*m)
    (he : Stage V ψ a r N m b k d x y σ) :
    ∃ R, Trim N m b R ∧ R x = Tile.grid m ∧ R y = Tile.grid m ∧
      ∀ i, Tile.Grid N i → Strip (mark ψ j D σ V) (fee a c k) i (R i) := by
  have h₀ (i : Point) : ∃ X : Finset Point, X ⊆ Tile.grid m ∧ m*m ≤ X.card+2*b ∧
      (i = x ∨ i = y → X = Tile.grid m) ∧
      (Tile.Grid N i → Strip (mark ψ j D σ V) (fee a c k) i X) := by
    by_cases hi : Tile.Grid N i
    · by_cases hv : i = x ∨ i = y
      · have hh : tested ψ V (bed m i) 1 a r d σ := hv.elim
          (fun e => e.symm ▸ he.left) (fun e => e.symm ▸ he.right)
        refine ⟨Tile.grid m,Subset.rfl,by simp,fun _ => rfl,fun _ l hl z hz => ?_⟩
        exact (hp.edge h ha hd hi hh l hl z hz).trans
          (mul_le_mul_of_nonneg_right (fee_mono ha h.price hk) (value_pos h.floor.le))
      obtain ⟨X,hX,hC,hT⟩ := hp.reduce h ha (hd.trans_le hk) hi hb (he.bulk i (mem_grid.mpr hi))
      exact ⟨X,hX,hC,fun e => (hv e).elim,fun _ => hT⟩
    exact ⟨Tile.grid m,Subset.rfl,by simp,fun _ => rfl,fun e => (hi e).elim⟩
  choose R hR hC hE hW using h₀
  exact ⟨R,⟨fun i _ => hR i,fun i _ => hC i⟩,hE _ (Or.inl rfl),hE _ (Or.inr rfl),hW⟩

def risk (a r : ℝ) (N m b k d : ℕ) :=
  N*(N:ℝ)*((((m*m:ℝ)^b)^2)*loss a r k) + ((m*m:ℝ)^2*loss a r d+(m*m:ℝ)^2*loss a r d)

theorem Plot.stage (hp : Plot V (beds N m) T n s) (ht : Sample ψ a r u w)
    (hk : 0 < k) (hd : 0 < d) (hx : Tile.Grid N x) (hy : Tile.Grid N y)
    (hb : u*(k+4)^2 ≤ b*s) (he : u*(d+4)^2 ≤ s)
    (hv : ∀ i, Tile.Grid N i → InView V (bed m i) w) :
    Sure ψ (risk a r N m b k d) (Stage V ψ a r N m b k d x y) := by
  have hu (i) (hi : i ∈ Tile.grid N) := hp.all ht hk (block_sub (mem_grid.mp hi) m) hb (hv i (mem_grid.mp hi))
  have hw (i) (hi : Tile.Grid N i) := hp.all ht hd (block_sub hi m) (b:=1) (by rwa [one_mul]) (hv i hi)
  simp only [block_card,Nat.cast_mul,pow_one] at hu hw
  unfold risk
  rw [← Nat.cast_mul,← grid_card N]
  exact ((Sure.bunch (Tile.grid N) _ hu).mix ((hw _ hx).mix (hw _ hy))).mono le_rfl
    (fun _ e => ⟨e.1,e.2.1,e.2.2⟩)

end XY.Square.Weave
