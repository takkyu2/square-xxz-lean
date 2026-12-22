module

public import XXZ.Tiles

/-!
# Site and edge observations across the seams of the tiling
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Blocks

open Finset
open scoped Fin.CommRing

variable {w h : ℕ} [NeZero w] [NeZero h] {ψ : Wave (Tile w h)}

theorem avg_real (ψ : Wave (Tile w h)) (v : Word Cell) :
    (avg ψ v).re =
      (∑ p : Tile w h, (tile ψ (relabel (origin p + ·) v)).re) / (Fintype.card (Tile w h):ℝ) := by
  rw [avg_eval,← Complex.ofReal_natCast,← Complex.ofReal_inv]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.re_sum,div_eq_inv_mul]

theorem tile_pair (ψ : Wave (Tile w h)) (p q : Tile w h) :
    pair (tile ψ) (origin p) (origin q) = pair (pureMoments ψ) p q := by
  simp [pair,tile,copies,used,select,code_origin]

theorem avg_rho (ψ : Wave (Tile w h)) :
    rho (avg ψ) = (∑ p, pair (pureMoments ψ) p p) / (Fintype.card (Tile w h):ℝ) := by
  rw [rho,avg_real]
  simp only [relabel_cons,relabel_nil,add_zero]
  exact congrArg (· / (Fintype.card (Tile w h):ℝ))
    (sum_congr rfl fun p _ => tile_pair ψ p p)

theorem avg_kinetic (ψ : Wave (Tile w h)) :
    kinetic (avg ψ) =
    (∑ p : Tile w h, ∑ a, 2 * pair (tile ψ) (origin p) (origin p + step a)) /
      (Fintype.card (Tile w h):ℝ) := by
  simp only [kinetic,corr,avg_real,relabel_cons,relabel_nil,add_zero,pair,← sum_div,
    ← mul_div_assoc,mul_sum]
  rw [sum_comm]

theorem tile_same (ψ : Wave (Tile w h)) (p q : Tile w h) :
    joint (tile ψ) (origin p) (origin q) = joint (pureMoments ψ) p q := by
  simp [joint,tile,copies,used,select,code_origin]

theorem tile_seam (ψ : Wave (Tile w h)) (p : Tile w h) (x : Cell)
    (he : high w h x ≠ 0) :
    tile ψ [(origin p,true),(x,false)] =
      pureMoments ψ [(p,true)] * pureMoments ψ [(low w h x,false)] ∧
    tile ψ [(origin p,true),(origin p,false),(x,true),(x,false)] =
      pureMoments ψ [(p,true),(p,false)] *
      pureMoments ψ [(low w h x,true),(low w h x,false)] := by
  have h' : code w h x = (high w h x,low w h x) := rfl
  simp [tile,copies,used,select,code_origin,h',he,Ne.symm he]

theorem tile_hard (hu : mass ψ = 1)
    (hz : ∀ (p : Tile w h) (a : Bool), joint (tile ψ) (origin p) (origin p + step a) = 0) :
    HardSquare (avg ψ) := by
  rw [hard_iff]
  refine ⟨avg_ti hu, sum_eq_zero fun a _ => ?_⟩
  rw [joint,avg_real]
  simp only [relabel_cons,relabel_nil,add_zero]
  exact (congrArg (· / (Fintype.card (Tile w h):ℝ))
    (sum_eq_zero fun p _ => hz p a)).trans (zero_div _)

variable {X : Type} [Fintype X]
def positive (v : Wave X) := ∀ σ, ∃ r : ℝ, 0 ≤ r ∧ v σ = r

theorem product_nn {x y : ℂ} (hx : ∃ r : ℝ, 0 ≤ r ∧ x = r) (hy : ∃ r : ℝ, 0 ≤ r ∧ y = r) :
    0 ≤ (x*y).re := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  rw [← Complex.ofReal_mul,Complex.ofReal_re]; exact mul_nonneg ha hb

theorem positive.word {v : Wave X} (hv : positive v) (u : Word X) :
    ∃ r : ℝ, 0 ≤ r ∧ pureMoments v u = r := by
  have he (σ) : ∃ r : ℝ, 0 ≤ r ∧ (wordOp u *ᵥ v) σ = r := by
    induction u generalizing σ with
    | nil => simpa using hv σ
    | cons z u ih =>
      rw [wordOp_cons,← Matrix.mulVec_mulVec,ladder_action_dec]
      split
      · exact ih _
      exact ⟨0,le_rfl,by simp⟩
  choose a ha he' using he
  choose b hb hf using hv
  refine ⟨∑ σ, b σ * a σ,sum_nonneg (fun i _ => mul_nonneg (hb i) (ha i)),?_⟩
  simp only [pureMoments,ev,he',hf,Complex.conj_ofReal,Complex.ofReal_sum,Complex.ofReal_mul]

theorem pair_positive (hv : positive ψ) (p : Tile w h) (x : Cell) :
    0 ≤ pair (tile ψ) (origin p) x := by
  by_cases he : high w h x = 0
  · have h₁ : origin (low w h x) = x := by
      simpa [he,show chunk w h 0 = 0 by ext <;> simp [chunk]] using split w h x
    rw [← h₁,tile_pair,pair]
    obtain ⟨r,hr,e⟩ := hv.word [(p,true),(low w h x,false)]
    rwa [e,Complex.ofReal_re]
  rw [pair,(tile_seam ψ p x he).1]
  exact product_nn (hv.word _) (hv.word _)

end XY.Square.Blocks
