module

public import XXZ.DriveInsert
public import XXZ.SourcesProfile

/-!
# One weakened kinetic bond in the disk-stable cone
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}

def link (x y : X) := hop x y + hop y x

def edge (L : ℕ) (x : Site L) (o : Bool) (t K : ℝ) :=
  (t:ℂ) • (bond L x o + (bond L x o)ᴴ) - (K:ℂ) • densityBond L x o

theorem link_h (x y : X) : (link x y).IsHermitian := by
  simp only [Matrix.IsHermitian,link,conjTranspose_add,hop_adj,add_comm]

theorem link_norm (x y : X) : ‖link x y‖ ≤ 2 :=
  (norm_add_le ..).trans ((add_le_add (hop_le x y) (hop_le y x)).trans (by norm_num))

theorem edge_ready (x : Site L) (o : Bool) (h : |K| ≤ 2*t) :
    Ready (edge L x o t K) := by
  intro s hs
  simp only [edge,bond,hop_adj,smul_sub,smul_smul,← Complex.ofReal_mul]
  apply Disk.physical_bond (neighbor_ne L x o) (mul_nonneg hs (by linarith [abs_nonneg K]))
  rw [abs_mul,abs_of_nonneg hs]
  linarith only [mul_le_mul_of_nonneg_left h hs]

theorem replace_sum {J : Type} [Fintype J] (T : J → Op (Site L)) (j : J)
    {A : Op (Site L)} (h : ∀ i, Ready (T i)) (ha : Ready (T j + A)) :
    Ready ((∑ i, T i) + A) := by
  have hh (s : Finset J) : Ready (∑ i ∈ s, T i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      exact (Pin.Push.zero (Pin.test (Site L) 1)).ready
    | @insert i s hs ih =>
      rw [sum_insert hs]
      exact (h i).add ih
  rw [← sum_erase_add _ _ (mem_univ j),add_assoc]
  exact (hh _).add ha

theorem gen_eq (p : Parameters) (C : ℝ) (L : ℕ) :
    C • gen p L =
      (∑ x, ∑ o, edge L x o (C*p.1) (C*p.2.1)) +
      (∑ x : Site L, ((C*p.2.2:ℝ):ℂ) • hop x x) +
      ((C*bottom p L:ℝ):ℂ) • (1:Op (Site L)) := by
  rw [← Complex.coe_smul]
  simp only [gen,hamiltonian,interaction,edge,
    smul_add,smul_sum,sum_sub_distrib,sum_add_distrib,smul_smul,Complex.ofReal_mul]
  simp only [← smul_add,← smul_sum]
  module

theorem ready_constant (a : ℝ) : Ready (a • (1 : Op X)) := by
  intro s _
  rw [← Complex.coe_smul,smul_smul,Disk.basis_smul,Disk.basis_one]
  exact Disk.scalar_gen _

theorem ready_cut (x : Site L) (o : Bool) (ha : 0 ≤ a) (hc : 0 ≤ C)
    (h : 2*a ≤ C*(2*p.1 - |p.2.1|)) :
    Ready (tilt p C ((-a) • link x (x+project L (step o)))) := by
  have hk : |C*p.2.1| ≤ 2*(C*p.1-a) := by rw [abs_mul,abs_of_nonneg hc]; linarith
  have hb (y : Site L) (d : Bool) := edge_ready y d
    (show |C*p.2.1| ≤ 2*(C*p.1) by linarith)
  rw [tilt,gen_eq,add_right_comm]
  conv => arg 1; lhs; rw [add_right_comm]
  refine Ready.add (Ready.add ?_ (Sources.sum_ready _ (fun y s _ => ?_))) ?_
  · refine replace_sum _ x (fun y => Sources.sum_ready _ (hb y)) ?_
    refine replace_sum _ o (hb x) ?_
    have he := edge_ready x o hk
    convert he using 1
    simp only [edge,link,bond,hop_adj,← Complex.coe_smul]
    push_cast
    module
  · rw [smul_smul,← Complex.ofReal_mul]
    exact Disk.number_gen _ _
  · rw [Complex.coe_smul]
    exact ready_constant _

end XY.Square.Drive
