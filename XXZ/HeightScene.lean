module

public import XXZ.HeightShort
public import XXZ.HeightValue

/-!
# Comparison between cells using a single surviving directed exchange
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Height

open Upper Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder
open Crossing SwapTail

variable {Y : Type} [Fintype Y] {A B V W T U : Op Y} {u v : Wave Y}
  {n d k : ℕ} {a b c s t r ε : ℝ} {M : ℂ → Op Y}
  {α β γ δ : ℝ}
variable {L N : ℕ} {p q : Parameters} {S : Finset (Site L)} {H : ℝ} {ψ : Wave (Site L)} {o : Site L}
variable {j x y z : Site L} {σ τ : Config (Site L)} {t₀ K μ h E : ℝ}
variable {F G R T : Finset (Site L)} {m ℓ : ℕ} {D : ℝ}

structure Scene (ψ : Wave (Site L)) (j : Site L) (T : Finset (Site L)) (D c : ℝ) (n : ℕ)
    (σ : Config (Site L)) : Prop where
  law : Upper.Law (modulus ψ)
  full : ∀ τ, ψ τ ≠ 0
  anchor : σ j = true
  inside : j ∈ T
  floor : 0 < D
  cap : D ≤ 1
  price : 1 ≤ c
  tame : Tame ψ j T D c n σ

theorem Scene.turn (h : Scene ψ j T D c n σ) (hz : z ∈ T) (hy : y ∈ T) (he : Close n z y) :
    ‖ψ (SwapTail.turn z y σ)‖ ≤ c * ‖ψ σ‖ := by
  have hl := h.tame j h.inside z hz y hy he
  rw [lift_eq,toggle_twice] at hl
  exact hl.trans (max_le (mul_le_mul_of_nonneg_right (h.cap.trans h.price) (norm_nonneg _)) le_rfl)

theorem Scene.moved (h : Scene ψ j T D c n σ) (hz : z ∈ T) (hy : y ∈ T) (he : Close n z y)
    (hx : x ∈ T) (hl : ‖ψ (lift j x σ)‖ ≤ value ψ j D σ G) :
    ‖ψ (SwapTail.turn z y (lift j x σ))‖ ≤ c * value ψ j D σ G := by
  apply (h.tame x hx z hz y hy he).trans
  exact max_le (floor_le.trans (le_mul_of_one_le_left (value_pos h.floor.le) h.price))
    (mul_le_mul_of_nonneg_left hl (zero_le_one.trans h.price))

theorem replace (hj : σ j = true) (hz : σ z = true) (hx : σ x = false) (hn : z ≠ j) :
    SwapTail.turn z j (lift j x σ) = SwapTail.turn z x σ := by
  have hk : lift j x σ z = true := by rw [lift_eq,off (diff hz hx),off hn,hz]
  have hl : lift j x σ j = false := by rw [lift_eq,off (diff hj hx)]; simp [toggle,hj]
  rw [← lift_out hk hl,← lift_out hz hx,lift_eq,lift_eq,lift_eq,swap_bits j z,swap_bits j x,
    toggle_twice,swap_bits z x]

theorem Scene.comp (h : Scene ψ j T D c n σ) (hs : F ⊆ T) (hg : G ⊆ T)
    (hd : Disjoint F G) (hw : ∀ z ∈ F, ∀ y ∈ F, Close n z y)
    (hr : z ∈ F) (hu : x ∈ G) (hz : σ z = true) (hx : σ x = false)
    (hl : value ψ j D σ G < value ψ j D σ F) :
    ‖ψ (SwapTail.turn z x σ)‖ * value ψ j D σ F ≤
      8*c*‖ψ σ‖*value ψ j D σ G := by
  have h₀ := value_pos (ψ:=ψ) (σ:=σ) (j:=j) (S:=G) h.floor.le
  have h₁ := value_le (ψ:=ψ) (σ:=σ) (j:=j) (S:=F) h.cap
  have hc := h.price
  have h₂ := low h.anchor hx hu (hl.trans_le h₁)
  have hh : (c*value ψ j D σ G)*‖ψ σ‖ ≤ 8*c*‖ψ σ‖*value ψ j D σ G := by
    linarith only [mul_nonneg (mul_nonneg (zero_le_one.trans hc) h₀) (norm_nonneg (ψ σ))]
  by_cases hn : z = j
  · subst z
    rw [← lift_out h.anchor hx]
    exact (mul_le_mul (h₂.trans (le_mul_of_one_le_left h₀ hc)) h₁
      (value_pos h.floor.le) (mul_nonneg (zero_le_one.trans hc) h₀)).trans hh
  obtain ⟨y,hy,ht,hv⟩ := witness (floor_le.trans_lt hl)
  have he := hw _ hr _ hy
  have hm := h.moved (hs hr) (hs hy) he (hg hu) h₂
  by_cases hj : y = j
  · subst y
    rw [replace h.anchor hz hx hn] at hm
    exact (mul_le_mul hm h₁ (value_pos h.floor.le) (mul_nonneg (zero_le_one.trans hc) h₀)).trans hh
  rw [off hj] at ht
  apply (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
  apply (rotate h.law h.full h.anchor hz hx ht hn (fun hxy => disjoint_left.mp hd hy (hxy ▸ hu))).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
    (mul_le_mul h₂ (h.turn (hs hr) (hs hy) he) (norm_nonneg _) h₀)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq
  ring

end XY.Square.Height
