module

public import XXZ.WallGap
public import XXZ.RouteTail

/-!
# A diagonal normalization of wall amplitudes with summable incoming transitions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Gauge (D : ι → Index ι) (w : Index ι → ℝ) (p B : ℝ) : Prop where
  reg : Regular D
  low : ∀ A, 1 ≤ w A
  mono : ∀ {A C}, A ⊆ C → w A ≤ w C
  glue : ∀ {A C x}, x ∈ A → x ∈ C → w (A ∪ C) ≤ w A * w C
  cap : ∀ e, w (reach D e) ≤ p
  half : 1 ≤ p
  two : p ≤ 2
  tail : ∀ A, A.Nonempty → ∑ e, w A / w (insert e A) ≤ B * A.card
  bn : 0 ≤ B
  symm : ∀ e f, ∃ r : Equiv.Perm ι, Action D r ∧ r e = f ∧ ∀ A, w (r.finsetCongr A) = w A

namespace Gauge

variable {w : Index ι → ℝ} {D : ι → Index ι} {p B : ℝ}

theorem pos (g : Gauge D w p B) (A) : 0 < w A :=
  zero_lt_one.trans_le (g.low A)

theorem join (g : Gauge D w p B) {e : ι} {F : Index ι} (hf : F ∈ near D e) :
    w (F ∪ reach D e) ≤ p * w F := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (mem_filter.mp hf).2
  exact (g.glue hx hy).trans ((mul_le_mul_of_nonneg_left (g.cap _) (g.pos _).le).trans_eq
    (mul_comm _ _))

theorem insert (g : Gauge D w p B) {e : ι} {F : Index ι}
    (hf : F ∈ near D e) (A : Index ι) :
    w ((A ∪ F) ∪ reach D e) ≤ w (A ∪ reach D e) * w F := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (mem_filter.mp hf).2
  rw [union_right_comm]
  exact g.glue (mem_union_right A hy) hx

theorem equal (_g : Gauge D w p B) (e : ι) (A : Index ι) :
    w ((A ∆ D e) ∪ reach D e) = w (A ∪ reach D e) := by
  congr 1
  ext
  simp only [mem_symmDiff,reach,mem_union,mem_insert]
  tauto

end Gauge

open Route

theorem gauge {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) (hp : premium a ≤ 2) (L : ℕ) :
    Gauge (boundary (L := L)) (Route.cost (fare a)) (premium a) (budget a) := by
  have ht := Route.travel ha L
  refine ⟨regular L,Route.low ht,fun h => Route.mono ht h,fun h k => Route.glue ht h k,Route.cap ha,
    one_le_pow₀ (by linarith),hp,fun _ h => Route.sum_ratio ht (Route.edge_sum ha hu) h,Route.budget_nonneg _,?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩
  by_cases h : i = j
  · subst j
    refine ⟨_,board_action (translation_steps L (y-x)),Prod.ext (sub_add_cancel y x) rfl,
      Route.renamed ht ?_⟩
    intro e f
    simp [fare]
  have hq : flipAxes i = j := by cases i <;> cases j <;> simp_all [flipAxes]
  let z := y - exchangeAxes L x
  have he : PreservesSteps ((exchangeAxes L).trans (Equiv.addLeft z)) flipAxes := by
    intro u k
    change z + exchangeAxes L (u+_) = z + exchangeAxes L u + _
    rw [square_steps L u k,add_assoc]
  refine ⟨_,board_action he,Prod.ext (sub_add_cancel y (exchangeAxes L x)) hq,Route.renamed ht ?_⟩
  intro e f
  simp [fare,Jastrow.radius,exchangeAxes,max_comm]

end XY.Square.Walls
