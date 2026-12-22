module

public import XXZ.AxisTurn

/-!
# Bond identity and infinite-volume variational principle in the rotated basis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.EasyAxis

open Finset CellOrder Neel Switch

variable {L : ℕ} {t K r s ε : ℝ} {ω η : State} {x y : Cell} {X : Type} [Fintype X]

def normal (t K : ℝ) := (K-2*t)/4
def anomalous (t K : ℝ) := (K+2*t)/4

def bond (t K c : ℝ) (ω : State) (x y : Cell) :=
  2*t*(corr ω x y).re - K * (joint ω x y - ((corr ω x x).re + (corr ω y y).re)/2) +
    2*c*double ω x y

theorem bond_turn (h : Local ω) (x : Cell) (a : Bool) (t K : ℝ) :
    bond (normal t K) (-2*t) (anomalous t K) (change ω) x (x+step a) =
      bond t K 0 ω x (x+step a) - (K+2*t)/4 := by
  let y := x + step a
  have hn : x ≠ y := by cases a <;> simp [y,step]
  have he : signAt x * signAt y = -1 := by
    simp only [y,signAt,← Complex.ofReal_mul,stagger_add,stagger_step,← mul_assoc,stagger_unit,
      one_mul,Complex.ofReal_neg,Complex.ofReal_one]
  have hd (η : State) : double (gauge η) x y = -double η x y := by
    simp [double,Neel.gauge,rotate,wordPhase,he]
  have hs := sum_spin h hn
  have hg := exchange_spin qu h hn
  unfold Neel.exchange at hg
  change bond _ _ _ _ x y = bond _ _ _ _ x y - _
  rw [bond,change,gauge_corr,he,neg_one_mul,Complex.neg_re,gauge_joint,gauge_diag,gauge_diag,hd]
  unfold normal anomalous bond
  linear_combination (-K/2-t) * hs + (t/2) * hg

def value (t K c : ℝ) (ω : State) :=
  -densityEnergy t K (2*K) ω + 2*c*∑ a, double ω 0 (step a)

theorem value_bond (h : TI ω) (t K c : ℝ) :
    value t K c ω = ∑ a, bond t K c ω 0 (step a) := by
  have he (x : Cell) : (corr ω x x).re = rho ω := diag_pair h x
  simp only [value,densityEnergy,bond,pairs,he,Fintype.sum_bool]
  ring

theorem mean_bond (ω : State) (a : Bool) (t K c : ℝ) :
    bond t K c (cellMean 1 ω) 0 (step a) =
      block 1 (fun i => bond t K c ω (liftSite 1 i) (liftSite 1 i+step a)) := by
  simp only [bond,double,joint,corr,mean_word,atPos,block,Shifts.word,plane,relabel,
    List.map_cons,List.map_nil,add_zero,Complex.re_sum,Complex.smul_re,smul_eq_mul,
    mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_div]
  exact sum_congr rfl fun _ _ => by ring

theorem mean_value (h : Repeats 1 ω) (t K : ℝ) :
    value (normal t K) (-2*t) (anomalous t K) (cellMean 1 (change ω)) =
      -densityEnergy t K (2*K) (cellMean 1 ω) - (K+2*t)/2 := by
  have he : -densityEnergy t K (2*K) (cellMean 1 ω) = value t K 0 (cellMean 1 ω) := by
    simp [value]
  have hf (f : Site 1 → ℝ) (c : ℝ) : block 1 (fun i => f i - c) = block 1 f - c := by
    conv => rhs; rhs; rw [← block_const 1 c]
    simp only [block,smul_sub,sum_sub_distrib]
  rw [he,value_bond (mean_ti (change_repeat h)),value_bond (mean_ti h)]
  simp only [mean_bond,bond_turn h.1,hf,Fintype.sum_bool]
  ring

def Best (t K c : ℝ) (ω : State) :=
  TI ω ∧ ∀ η, TI η → value t K c η ≤ value t K c ω

theorem best (h : PeriodicMin t K (2*K) 1 ω) :
    Best (normal t K) (-2*t) (anomalous t K) (cellMean 1 (change ω)) := by
  refine ⟨mean_ti (change_repeat h.1),fun η hη => ?_⟩
  obtain ⟨ξ,hξ,he⟩ := onto hη
  have hh := mean_value hξ t K
  rw [he,mean_of_ti hη] at hh
  rw [hh,mean_value h.1]
  exact sub_le_sub (neg_le_neg (h.2.2 _ (mean_ti hξ))) le_rfl

end XY.Square.EasyAxis
