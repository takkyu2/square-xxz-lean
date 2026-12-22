module

public import XXZ.RadiusContext

/-!
# The first bad radius at fixed volume, parameters and total power budget
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Radius

open Finset Sources Network XY.Square.Mesh Matrix Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype κ] {U : Ultrafilter ι}
  {p q : Parameters} {d : Regime U p} {J : Marks d κ} {X Y : κ → ℝ}
  {s t a b c r h δ ε M : ℝ} {n k N m L : ℕ} {v : Cell} {A B : Op (Site L)}


def Good (p q : Parameters) (L : ℕ) (t c s : ℝ) (n : ℕ) :=
  ∀ v : Cell, Reach.span v ≤ n → probe q s L v t < threshold p t c

def budget (m : ℕ) (s : ℝ) (n : ℕ) := s^(m+1) * (n+1:ℝ)

theorem budget_lower (hs : 0 < s) (m n : ℕ) : s^(m+1) ≤ budget m s n :=
  le_mul_of_one_le_right (pow_nonneg hs.le _) (by simp)

structure Admissible (p q : Parameters) (L m : ℕ) (s : ℝ) (n : ℕ) (ε : ℝ) : Prop where
  pos : 0 < s
  price : budget m s n < ε
  frame : Frame p q s ε L

def Uniform (p : Parameters) (t c : ℝ) (m : ℕ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ q L s n, Admissible p q L m s n ε → Good p q L t c s n

structure Record (p q : Parameters) (L : ℕ) (t c : ℝ) (m : ℕ) (s : ℝ) (n : ℕ) (ε : ℝ) : Prop
    extends Admissible p q L m s n ε where
  bad : ¬ Good p q L t c s n
  first : ∀ k < n, ∀ a : ℝ, s ≤ a → budget m a k ≤ budget m s n → Good p q L t c a k

theorem record_exists (hu : ¬ Uniform p t c m) (he : 0 < ε) :
    ∃ q L s n, Record p q L t c m s n ε := by
  let bad := fun n => ∃ q L s, Admissible p q L m s n ε ∧ ¬ Good p q L t c s n
  have hh : ∃ n, bad n := by
    unfold Uniform at hu
    push Not at hu
    obtain ⟨q,L,s,n,hb,hn⟩ := hu ε he
    exact ⟨n,q,L,s,hb,hn⟩
  obtain ⟨q,L,s,ha,hn⟩ := Nat.find_spec hh
  refine ⟨q,L,s,Nat.find hh,ha,hn,?_⟩
  intro k hk a hb h
  exact of_not_not fun hbad => Nat.find_min hh hk ⟨q,L,a,
    ⟨ha.pos.trans_le hb,h.trans_lt ha.price,ha.frame.relax le_rfl ha.pos hb⟩,hbad⟩

theorem Record.smaller (h : Record p q L t c m s n ε) {A : ℕ} (hA : 1 < A) (ha : 1 ≤ a)
    (hk : a^(m+1) ≤ A) (hn : 2*A ≤ n) :
    Good p q L t c (a*s) (n/(2*A)) := by
  have he : 2*A*(n/(2*A)) ≤ n := Nat.mul_div_le ..
  apply h.first _ (Nat.div_lt_self (by omega) (by omega)) _ (le_mul_of_one_le_left h.pos.le ha)
  have hb : A*(n/(2*A)+1) ≤ n := by
    rw [Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_assoc] at he
    omega
  have hb' : (A:ℝ)*((n/(2*A):ℕ)+1:ℝ) ≤ (n:ℝ)+1 := by
    apply le_trans _ (le_add_of_nonneg_right zero_le_one)
    exact_mod_cast hb
  rw [budget,budget,mul_pow,mul_comm (a^(m+1)),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hk (by positivity)).trans hb') (pow_nonneg h.pos.le _)

end XY.Square.Radius
