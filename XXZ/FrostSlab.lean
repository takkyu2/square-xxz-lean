module

public import XXZ.FrostSample

/-!
# Translation averaging of the squared staggered spin in a sliding spatial window
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Frost

open Finset Matrix NormedSpace Disk Upper
open scoped Matrix.Norms.L2Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X : Type} [Fintype X] {A B : Op X} {ε s δ : ℝ} {n : ℕ}

open Walls

variable {f : Field (Site L)} {e : Edge L} {ψ : Wave (Site L)}

theorem real_mean (L : ℕ) (ψ : Wave (Site L)) (w : Word Cell) :
    volume L * (averaged L ψ w).re =
      ∑ i, (ev ψ (wordOp (relabel (shiftMap L i) w))).re := by
  rw [averaged_eq,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum,
    ← mul_assoc,mul_inv_cancel₀ (volume_pos L).ne',one_mul]
  rfl

theorem slab (ho : 2 ∣ L+3) (hv : mass ψ = 1) (x y : Cell) :
    ∑ i : Site L, (ev ψ (diag fun σ => reading ho (shiftMap L i x) σ *
      reading ho (shiftMap L i y) σ)).re = 4 * volume L * checkerCorr (averaged L ψ) x y := by
  simp only [read_pair ho hv, mul_assoc (4:ℝ) (Crown.sign ho _:ℝ),signs,
    ← Finset.mul_sum,sum_sub_distrib,sum_add_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul]
  have hx (x : Cell) := real_mean L ψ [(x,true),(x,false)]
  have hy := real_mean L ψ [(x,true),(x,false),(y,true),(y,false)]
  simp only [relabel_cons,relabel_nil,joint_word,hop_word] at hx hy
  rw [← hy,← hx,← hx]
  unfold checkerCorr Square.joint corr volume
  ring

def block (ho : 2 ∣ L+3) (F : Finset Cell) (i : Site L) (σ : Config (Site L)) :=
  (∑ x : F, reading ho (shiftMap L i x) σ) / F.card

def slabSum (ho : 2 ∣ L+3) (F : Finset Cell) : Field (Site L) :=
  fun σ => ∑ i, block ho F i σ ^ 2

theorem slabMatrix (ho : 2 ∣ L+3) (F : Finset Cell) :
    diag (slabSum ho F) = (((F.card:ℝ)^2)⁻¹:ℝ) •
      (∑ x : F, ∑ y : F, ∑ i : Site L, diag fun σ =>
        reading ho (shiftMap L i x) σ * reading ho (shiftMap L i y) σ) := by
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    have hh (i : Site L) : block ho F i σ ^ 2 =
        (∑ x : F, ∑ y : F, reading ho (shiftMap L i x) σ * reading ho (shiftMap L i y) σ) /
          (F.card:ℝ)^2 := by rw [block,div_pow,pow_two (∑ _ : F, _),sum_mul_sum]
    simp only [diag,diagonal_apply_eq,Matrix.smul_apply,Matrix.sum_apply,slabSum,hh,
      Complex.real_smul,← Complex.ofReal_sum,← Complex.ofReal_mul,← inv_mul_eq_div]
    rw [← Finset.mul_sum,sum_comm (s:=univ (α:=Site L))]
    congr 2
    exact sum_congr rfl fun _ _ => sum_comm
  simp [diag,Matrix.sum_apply,h]

end XY.Square.Frost
