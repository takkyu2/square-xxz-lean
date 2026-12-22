module

public import XXZ.BandsBudget

/-!
# Only the incident bonds contribute at each step of a nested commutator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Dots Pulse.Iso
open scoped Matrix.Norms.L2Operator
open Strand

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {i j : Site L} {a b : ℝ} {U V : Op (Site L)}
  {n m : ℕ} {A B : Op (Site L)} {s : Finset (Site L)}

def fringe (s : Finset (Site L)) := s.biUnion fun x => univ.image (Near.fromNode x)

theorem fringe_card (s : Finset (Site L)) : (fringe s).card ≤ s.card*4 := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ s, 4 := sum_le_sum fun _ _ => card_image_le.trans (by simp)
    _ = _ := by simp

theorem fringe_iff (e : Near.Edge L) : e ∈ fringe s ↔ e.1 ∈ s ∨ Near.dst e ∈ s := by
  rw [fringe,mem_biUnion]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨⟨b,a⟩,_,rfl⟩ := mem_image.mp he
    cases b <;> simp [Near.fromNode,Near.dst,hx]
  rintro (h|h)
  · exact ⟨e.1,h,by_contra fun h => (Near.outside e h).1 rfl⟩
  exact ⟨Near.dst e,h,by_contra fun h => (Near.outside e h).2 rfl⟩

theorem step_pack (hk : 0 ≤ K) (hu : K ≤ 2) (hs : s.card ≤ n) (h : OnSites s A)
    (ha : ‖A‖ ≤ a) (e : Near.Edge L) (he : e ∈ fringe s) :
    Pack (Site L) (n+1) (2*a) (adOp (indexed L (piece (1/2) K (2*K)) e) A) := by
  refine .atom (insert e.1 (insert (Near.dst e) s)) ?_ ?_
    ((bond_comm_norm hk hu (neighbor_ne L e.1 e.2) _).trans (by gcongr))
  · rcases (fringe_iff e).mp he with hh|hh
    · rw [insert_comm,insert_eq_of_mem hh]
      exact (card_insert_le ..).trans (Nat.add_le_add_right hs _)
    rw [insert_eq_of_mem hh]
    exact (card_insert_le ..).trans (Nat.add_le_add_right hs _)
  intro y hy b
  simp only [mem_insert,not_or] at hy
  have h1 := comm_piece (A:=ladder y b) (fun d => ladder_commute hy.1 b d)
    (fun d => ladder_commute hy.2.1 b d) (1/2) K
  have h2 := h y hy.2.2 b
  exact (h1.mul_right h2).sub_right (h2.mul_right h1)

theorem step_local (hk : 0 ≤ K) (hu : K ≤ 2) (hs : s.card ≤ n) (h : OnSites s A)
    (ha : ‖A‖ ≤ a) :
    Pack (Site L) (n+1) (8*n*a) (adOp (hamiltonian (1/2) K (2*K) L) A) := by
  rw [box_eq,sum_ad]
  have he : ∀ e ∈ univ, e ∉ fringe s → adOp (indexed L (piece (1/2) K (2*K)) e) A = 0 := by
    intro e _ he
    rw [fringe_iff,not_or] at he
    exact sub_eq_zero.mpr (comm_piece (fun d => (h _ he.1 d).symm)
      (fun d => (h _ he.2 d).symm) (1/2) K).symm.eq
  rw [← sum_subset (subset_univ (fringe s)) he]
  apply (Pack.sum (step_pack hk hu hs h ha)).bound
  have hb : ((fringe s).card:ℝ) ≤ n*4 := by
    exact_mod_cast (fringe_card s).trans (Nat.mul_le_mul_right 4 hs)
  linarith only [mul_le_mul_of_nonneg_right hb ((norm_nonneg _).trans ha)]

end XY.Square.Bands
