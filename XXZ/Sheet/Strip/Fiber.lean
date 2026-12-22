module

public import XXZ.Sheet.Strip.Norm
public import XXZ.Sheet.Strip.Chain

/-!
# Reading a transfer matrix on selected physical coordinates

The spectator labels in the two copies of the state are equal.
This representation also covers products of disjoint insertions.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip.Transfer

open Matrix Finset
open scoped Kronecker

variable {d f g h A B : Type} [Fintype d] [Fintype f] [Fintype g] [Fintype h]
  [Fintype A] [Fintype B]

def On (e : (A × f) ≃ g) (Y : Mat g) (M : Mat A) : Prop :=
  ∀ i j p q, Y (e (i,p)) (e (j,q)) = if p = q then M i j else 0

omit [Fintype d] [Fintype h] [Fintype B] in
theorem On.mul {e : (A × f) ≃ g} {Y Z : Mat g} {M N : Mat A}
    (hY : On e Y M) (hZ : On e Z N) : On e (Y*Z) (M*N) := by
  intro i j p q
  rw [Matrix.mul_apply,← e.sum_comp,Fintype.sum_prod_type]
  simp only [hY _ _ _ _,hZ _ _ _ _,ite_mul,mul_ite,zero_mul,mul_zero]
  by_cases hp : p = q
  · subst q
    simp [Matrix.mul_apply]
  · simp [hp]

omit [Fintype d] [Fintype h] [Fintype B] [Fintype f] [Fintype g] [Fintype A] in
theorem On.one {e : (A × f) ≃ g} : On e 1 1 := by
  intro i j p q
  simp [Matrix.one_apply,e.injective.eq_iff,Prod.mk.injEq]
  split_ifs <;> simp_all

omit [Fintype d] [Fintype h] in
theorem On.both [DecidableEq A] [DecidableEq B] {e : ((A × B) × f) ≃ g} {Y Z : Mat g} {M : Mat A} {N : Mat B}
    (hY : On e Y (M ⊗ₖ 1)) (hZ : On e Z (1 ⊗ₖ N)) :
    On e (Y * Z) (M ⊗ₖ N) := by
  simpa only [← Matrix.mul_kronecker_mul, Matrix.mul_one,Matrix.one_mul] using hY.mul hZ

def marginal (T : A → f → Mat d) (ρ : Mat d) : Mat A :=
  Matrix.of fun i j => (send (T i) (T j) ρ).trace

omit [Fintype A] in
theorem marginal_apply (T : A → f → Mat d) (ρ : Mat d) (i j : A) :
    marginal T ρ i j = ∑ v, ((T i v)ᴴ * ρ * T j v).trace := by
  rw [marginal,Matrix.of_apply,send,trace_sum]

theorem read {e : (A × f) ≃ g} {Y : Mat g} {M : Mat A} {T : A → f → Mat d}
    {u : g → Mat d} {ρ : Mat d} (hp : ρ.PosSemidef) (hY : On e Y M)
    (hT : ∀ i v, u (e (i,v)) = T i v) :
    (density u ρ * Y).trace = ∑ i, ∑ j, M i j * marginal T ρ i j := by
  have hs : ∀ i j, density u ρ j i = density u ρ i j := by
    intro i j
    have hh := congrArg (fun D => D i j) (density_positive u hp).isHermitian.eq
    simpa using hh
  rw [trace_mul_comm]
  change ∑ i, (Y * density u ρ) i i = _
  rw [← e.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply]
  conv => lhs;arg 2; ext v; arg 2; ext w; rw [hs (e (i,v)) w]
  have hi (v : f) : ∑ w, Y (e (i,v)) w * density u ρ (e (i,v)) w =
      ∑ j, M i j * ((T i v)ᴴ * ρ * T j v).trace := by
    rw [← e.sum_comp,Fintype.sum_prod_type]
    simp [hY _ _ _ _,density,hT]
  simp_rw [hi,marginal_apply, Finset.mul_sum]
  rw [sum_comm]

omit [Fintype A] [Fintype B] in
theorem send_join (T U : f → Mat d) (W Z : g → Mat d) (X : Mat d) :
    send (join T W) (join U Z) X = send W Z (send T U X) := by
  simp only [send, Fintype.sum_prod_type, join, conjTranspose_mul,
    Finset.mul_sum, Finset.sum_mul,Matrix.mul_assoc]
  rw [sum_comm]

theorem receive_join (T U : f → Mat d) (W Z : g → Mat d) (Y : Mat d) :
    receive (join T W) (join U Z) Y = receive T U (receive W Z Y) := by
  simp only [receive,Fintype.sum_prod_type,join,conjTranspose_mul,
    Finset.mul_sum,Finset.sum_mul, Matrix.mul_assoc]

theorem trace_inner [DecidableEq d] (X : Mat d) : X.trace = inner X 1 := by
  simp [Transfer.inner]

theorem join_trace [DecidableEq d] (T U : f → Mat d) (W Z : g → Mat d) (X : Mat d) :
    (send (join T W) (join U Z) X).trace = inner (send T U X) (receive W Z 1) := by
  rw [send_join,trace_inner,dual]

end Strip.Transfer

end SquareBand
