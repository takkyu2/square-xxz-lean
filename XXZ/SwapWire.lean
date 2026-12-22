module

public import XXZ.SwapBall

/-!
# Current bounds from connected high-rate insertion sites
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.SwapTail

open Finset Matrix Expansion

variable {n j L : ℕ} {c s t K μ h E δ D : ℝ}
  {F : Finset (Edge L)} {m k : ℕ} {e d : Perm (Site L)} {x y z : Site L}
  {ψ : Wave (Site L)} {f : Test (Site L)} {p r a b : ℝ}
  {σ τ : Config (Site L)} {T : Finset (Site L)} {q : ℝ}
  {I : Finset (Site L × Site L)} {S : Finset (Config (Site L))}

def price (a δ : ℝ) (n : ℕ) := δ⁻¹*a^(2*n)*δ⁻¹
def stepCost (a : ℝ) (n : ℕ) := (4*a^2)^(2*n)
def wireCost (a δ : ℝ) (n m : ℕ) :=
  m * ((price a δ n)^2 * stepCost a n) * (4*n+1:ℝ)^4
def mistakes (a δ p q r : ℝ) (n d u : ℕ) :=
  q + (r+d*(δ⁻¹^2*(stepCost a n*p))) + u*(price a δ n ^ 2 * (stepCost a n*p))

theorem price_ge (ha : 1 ≤ a) (hd : 0 < δ) (hd' : δ ≤ 1) (n : ℕ) : 1 ≤ price a δ n := by
  have hv : 1 ≤ δ⁻¹ := (one_le_inv₀ hd).mpr hd'
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hv (one_le_pow₀ ha)) hv

theorem Via.good (hv : Via ψ δ T n m x y σ) (ht : 0 < t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L ψ) (hd : 0 < δ) (hd' : δ ≤ 1) (ha : 1 ≤ a)
    (hw : σ x = true → ‖ψ σ‖ ≤ δ⁻¹*a^(2*n)*‖ψ (toggle x σ)‖) :
    Reaches ψ (price a δ n) (arcs n T) m x y σ := by
  intro hx hy
  have hu : 0 < a := zero_lt_one.trans_le ha
  have h (j : Site L) (hj : δ < Shear.rate ψ σ j false) :
      Ready ψ (price a δ n) x σ j :=
    prepare ht hk hh hg hd hx (hw hx) (by positivity) hj
  apply Chain.rel hv
  rintro i j ⟨he,hi,hj⟩
  refine ⟨he,?_,?_⟩
  · rcases hi with rfl|hi
    · refine ⟨by simp [toggle,hx],?_⟩
      rw [lift_eq,toggle_twice]
      exact le_mul_of_one_le_left (norm_nonneg _) (price_ge ha hd hd' n)
    exact h i hi
  rcases hj with rfl|hj
  · have hn : j ≠ x := by rintro rfl; simp [hx] at hy
    simp [toggle,hn,hy]
  exact (h j hj).1

theorem wire (ht : 0 < t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L ψ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : Control ψ a p) (hv : Sure ψ q (Via ψ δ T n m x y))
    {U : Finset (Site L)} (hs : Sure ψ r (Has ψ δ U true)) (hu : ∀ i ∈ U, Close n x i) :
    OneWay ψ (price a δ n * a^(2*n))
      (mistakes a δ p q r n U.card (arcs n T).card) (wireCost a δ n m) x y := by
  have hw := removal hc hd (fun i hi => around_walk (hu i hi)) hs
  have ha := price_ge hc.ample hd hd' n
  have hz := hc.pos
  exact pass (r:=stepCost a n) (zero_le_one.trans ha) (by unfold stepCost; positivity)
    (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hc.ample)) (incident_overlap n T)
    (local_step hc) ((hv.mix hw).mono le_rfl
      (fun _ h => h.1.good ht hk hh hg hd hd' hc.ample h.2))

theorem transfer (ht : 0 < t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L ψ) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : Control ψ a p) (hv : Sure ψ q (Via ψ δ T n m x y))
    {U V : Finset (Site L)} (hu : ∀ i ∈ U, Close n x i) (hw : ∀ i ∈ V, Close n y i)
    (hs : Sparse ψ δ U) (hs' : Sparse ψ δ V) (hsize : U.card = V.card)
    {v : Wave (Site L)} (hm : mass v ≤ 1) :
    let r := Real.exp (-((8*δ)^2/24)*U.card)
    let B := mistakes a δ p q r n U.card (arcs n T).card
    let R := wireCost a δ n m
    ‖br v (current x y *ᵥ ψ)‖ ≤
      2*√((R+R) * (2*(ev v (gapOp t K μ h E L)).re/t)) + 2*√(B+B) := by
  have he := wire ht hk hh hg hd hd' hc hv (hs.sure ht hk hh hg hd true) hu
  have hf := wire ht hk hh hg hd hd' hc (hv.mono le_rfl (fun _ h => h.rev))
    (hs'.sure ht hk hh hg hd true) hw
  rw [← hsize] at hf
  have h₀ := hc.pos
  have h₁ := he.safe hf (one_le_mul_of_one_le_of_one_le
    (price_ge hc.ample hd hd' n) (one_le_pow₀ hc.ample))
  exact absolute ht hh hg hm (by unfold wireCost stepCost; positivity) h₁

end XY.Square.SwapTail
