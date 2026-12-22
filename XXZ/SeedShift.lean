module

public import XXZ.SeedAverage

/-!
# Averaging the measured transverse field over a square at bounded energy
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Seed

open Finset Matrix Selection Pulse.Iso Three Bootstrap
open scoped ComplexOrder

variable {t K μ h E s a b C D δ A : ℝ} {L n m N j r : ℕ} {ψ : Wave (Site L)}
  {q : Box t K μ} {u : Wave (Site q.L)} {f : Site q.L → ℝ}

structure Cost (q : Box t K μ) (D C : ℝ) : Prop where
  one : 1 ≤ D
  cost : 0 ≤ C
  bill : 16 * Near.magnitude t K μ ≤ D
  test : ∃ a b, 0 < a ∧ 0 ≤ b ∧ D+b ≤ a*C ∧ Gradient q a b

def shifted (q : Box t K μ) (u : Wave (Site q.L)) (f : Site q.L → ℝ) (z : Cell) :=
  ∑ i, f i * signal q u (i+project q.L z)

theorem Cost.unit_step (hc : Cost q D C) (hs : 0 < s)
    (hv : (ev u q.H).re ≤ D*s/(n:ℝ)^2) (hf : s*∑ i, (f i)^2 ≤ 1/(n:ℝ)^2)
    (k : Bool) (z : Cell) :
    shifted q u f z ≤ shifted q u f (z+step k) + C/(n:ℝ)^2 := by
  obtain ⟨a,b,ha,hb,hab,hg⟩ := hc.test
  let y := project q.L z
  have hh := hg u k (fun i => s*f (i-y))
  rw [← Equiv.sum_comp (Equiv.addRight y) (fun i => s*f (i-y) *
      (signal q u i - signal q u (i+project q.L (step k)))),
    ← Equiv.sum_comp (Equiv.addRight y) (fun i => (s*f (i-y))^2)] at hh
  simp only [Equiv.coe_addRight,add_sub_cancel_right,mul_pow,mul_assoc,← Finset.mul_sum,
    mul_sub,sum_sub_distrib] at hh
  rw [← sub_le_iff_le_add',shifted,shifted,project_add]
  apply le_of_mul_le_mul_left _ (mul_pos ha hs)
  have hl := add_le_add hv (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hf hs.le) hb)
  have hi := mul_le_mul_of_nonneg_right hab (by positivity : 0 ≤ s/(n:ℝ)^2)
  dsimp [y] at hh
  simp only [add_assoc] at hh
  simp only [div_eq_mul_inv] at hl hi ⊢
  linarith only [hh,hl,hi]

theorem Cost.path (hc : Cost q D C) (hs : 0 < s)
    (hv : (ev u q.H).re ≤ D*s/(n:ℝ)^2) (hf : s*∑ i, (f i)^2 ≤ 1/(n:ℝ)^2)
    (k : Bool) (z : Cell) (m : ℕ) :
    shifted q u f z ≤ shifted q u f (z+m • step k) + m*(C/(n:ℝ)^2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ]
    linarith only [ih,hc.unit_step hs hv hf k (z+m • step k)]

def vector (q : Box t K μ) (f : Site q.L → ℝ) := Instrument.mode W f *ᵥ q.v

theorem measure (q : Box t K μ) (u : Wave (Site q.L)) (f : Site q.L → ℝ) :
    (br u (vector q f)).re = ∑ i, f i*signal q u i := by
  simp only [vector,Instrument.mode,Matrix.sum_mulVec,Matrix.smul_mulVec,br_sum,br_smul,
    Complex.re_sum,Complex.re_ofReal_mul,signal]

theorem Cost.move (hc : Cost q D C) (hs : 0 < s)
    (hv : (ev u q.H).re ≤ D*s/(n:ℝ)^2) (hf : s*∑ i, (f i)^2 ≤ 1/(n:ℝ)^2)
    (hn : 0 < n) (hm : 0 < m) (hw : m ≤ 2*n) :
    (br u (vector q f)).re ≤
      (br u (vector q (convolve (Tile.patch q.L m) f))).re + 4*C/n := by
  rw [measure,measure]
  apply avg_step _ (populated hm _)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have hu := hc.path hs hv hf false 0 x.1
  have hv' := hc.path hs hv hf true (x.1 • step false) x.2
  have he : x.1 • step false + x.2 • step true = Tile.cell x := by
    ext <;> simp [step,Tile.cell]
  rw [zero_add] at hu
  rw [he] at hv'
  have hl : (x.1:ℝ)+x.2 ≤ 4*n := by
    rw [Tile.mem_grid,Tile.Grid] at hx
    exact_mod_cast (show x.1+x.2 ≤ 4*n by omega)
  have hb : ((x.1:ℝ)+x.2)*(C/(n:ℝ)^2) ≤ 4*C/n := by
    have := hc.cost
    apply (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ C/(n:ℝ)^2)).trans_eq
    field_simp
  simp only [shifted,project_zero,add_zero] at hu hv'
  unfold Tile.atSite
  linarith only [hu,hv',hb]

end XY.Square.Seed
