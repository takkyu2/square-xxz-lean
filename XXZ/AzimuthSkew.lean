module

public import XXZ.AzimuthTree

/-!
# Changing the radial factor on either side of a two-window current
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Azimuth

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace
open Cloud
open Weave
open Strand

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
  {P Q : Op (Site L)} {S T₁ : Finset (Site L)}
variable {J Y Z : Type} [Fintype J] [Fintype Y] [Fintype Z]
  [Nonempty J] [Nonempty Y] [Nonempty Z] {f₁ : J → Site L} {f₂ : Y → Site L}
variable {l j₀ n₁ n₂ r₁ r₂ N : ℕ} {D₁ D₂ : ℝ} {W F G : Op X}
variable {S₀ : Op X → Prop} {M : ℕ}

def flux (A B : Op X) := Aᴴ * B - Bᴴ * A

theorem flux_rev (A B : Op X) : flux A B = -flux B A := by rw [flux,flux,neg_sub]

theorem flux_le (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖flux A B‖ ≤ 2 :=
  (norm_sub_le ..).trans ((add_le_add (Kick.prod (adj_le ha) hb)
    (Kick.prod (adj_le hb) ha)).trans (by norm_num))

theorem len_neg (v : Wave X) : len (-v) = len v := by
  rw [← neg_one_smul ℂ v,len_scale]; simp

theorem len_sub (v w : Wave X) : len (v-w) ≤ len v + len w := by
  rw [sub_eq_add_neg]
  simpa only [len_neg] using len_add v (-w)

theorem flux_sym (A B : Op X) (v : Wave X) :
    len (flux A B *ᵥ v) = len (flux B A *ᵥ v) := by
  rw [flux_rev,neg_mulVec,len_neg]

theorem System.move (d : System S₀ H C δ) (hv : mass v = 1) (ha : Piece S₀ n A)
    (hb : Piece S₀ m B) (ha' : ‖A‖ ≤ 1) (hb' : ‖B‖ ≤ 1) :
    len (flux (A*factor A) B *ᵥ v) ≤
      2*len (flux A B *ᵥ v) + 4^(n+3)*(4^(max n m+1)*δ) := by
  have he : flux (A*factor A) B = factor A * flux A B + adOp (factor A) (Bᴴ*A) := by
    rw [flux,flux,conjTranspose_mul,factor_real,adOp]
    noncomm_ring
  have hu := d.comm (ha.factor d.adj ha') (Piece.prod
    (adj_le (hb'.trans (show (1:ℝ) ≤ 2 by norm_num))) (ha'.trans (by norm_num))
    ((hb.star d.adj).inc (le_max_right n m)) (ha.inc (le_max_left n m)))
  rw [he,add_mulVec,← mulVec_mulVec]
  exact (len_add ..).trans (add_le_add (len_mul (factor_le ha') le_rfl)
    ((len_mul hu (len_unit hv).le).trans_eq (mul_one _)))

theorem System.move_many (d : System S₀ H C δ) (hv : mass v = 1) (ha : S₀ A)
    (hb : S₀ B) (ha' : ‖A‖ ≤ 1) (hb' : ‖B‖ ≤ 1) (hn : n ≤ N) (hm : m ≤ N) :
    len (flux (unit A n) (unit B m) *ᵥ v) ≤ 2^n*len (flux A (unit B m) *ᵥ v) +
      (2^n-1)*(4^(4*N+3)*(4^(4*N+1)*δ)) := by
  induction n with
  | zero => rw [unit_zero]; simp
  | succ n ih =>
    rw [unit_succ]
    have nh : n ≤ N := by omega
    have ht := d.move hv ((units d.adj ha ha' n).inc (Nat.mul_le_mul_left 4 nh))
      ((units d.adj hb hb' m).inc (Nat.mul_le_mul_left 4 hm)) (unit_le ha' n) (unit_le hb' m)
    rw [max_self] at ht
    exact ht.trans ((add_le_add_left (mul_le_mul_of_nonneg_left (ih nh)
      (show (0:ℝ) ≤ 2 by norm_num)) _).trans_eq (by rw [pow_succ]; ring))

theorem System.move_both (d : System S₀ H C δ) (hv : mass v = 1) (ha : S₀ A)
    (hb : S₀ B) (ha' : ‖A‖ ≤ 1) (hb' : ‖B‖ ≤ 1) (hn : n ≤ N) (hm : m ≤ N) :
    len (flux (unit A n) (unit B m) *ᵥ v) ≤ 2^(n+m)*len (flux A B *ᵥ v) +
      2^(18*N+8)*δ := by
  have hh := d.move_many hv hb ha hb' ha' hm (Nat.zero_le N)
  rw [unit_zero,flux_sym,flux_sym B] at hh
  apply (d.move_many hv ha hb ha' hb' hn hm).trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^n)) _).trans
  have hd := d.scale
  have he : (2:ℝ)^(n+m)*(4^(4*N+3)*(4^(4*N+1)*δ)) ≤ 2^(18*N+8)*δ := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul (2:ℝ) 2 (4*N+3),← pow_mul (2:ℝ) 2 (4*N+1),← mul_assoc,← mul_assoc,
      ← pow_add,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hd
  rw [pow_add (2:ℝ) n m] at he ⊢
  linarith only [he,show 0 ≤ (4:ℝ)^(4*N+3)*(4^(4*N+1)*δ) by positivity]

end XY.Square.Azimuth
