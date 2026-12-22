module

public import XXZ.BandsAnnulus
public import XXZ.BandsTally

/-!
# Iterating annuli from the central square to the Brillouin zone
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Real

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {a b x y : ℝ} {i j : ℤ} {n m l : ℕ}
  {M : Moments} {w : Law} {k : Fin 7}
  {s v z : ℝ} {I J : ℕ} {P : Program} {F : Grid}
  {N D S R : ℕ} {Q : Box → Bill} {A : Bill}

def Billed (N R : ℕ) (P : Program) (Q : Bill) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ (M : Moments) (r : ℝ) (F : Grid),
    Eligible M → r ∈ Set.Icc (1/2:ℝ) 3 → OnGrid (N*(i+1)) (screen P) M r F →
    area (R*(i+1)) F ≤ 4*((N*(i+1):ℕ):ℝ)^2 * (Q M r + ε)

theorem Billed.weaken {A' : Bill} (h : Billed N R P A)
    (ha : ∀ M r, Eligible M → r ∈ Set.Icc (1/2:ℝ) 3 → A M r ≤ A' M r) :
    Billed N R P A' := by
  intro ε hε
  filter_upwards [h ε hε] with i hi M r F hm hr hg
  exact (hi M r F hm hr hg).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (ha M r hm hr) _) (by positivity))

theorem Billed.endgame (h : Billed N N P A) : Pays N P A := h

theorem Billed.start (hN : 0 < N) (hR : R ≤ N)
    (hv : ∀ x y k, screen P x y k ≤ 10)
    (hl : 120*(N:ℝ)*R + 360000000*(R:ℝ)^2 ≤ (N:ℝ)^2 * a) :
    Billed N R P (fun _ _ => a) := by
  intro ε hε
  refine Eventually.of_forall fun i M r F _ _ hg => ?_
  apply (hg.center hv (Nat.mul_le_mul_right (i+1) hR) (by positivity)).trans
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg ((i:ℝ)+1)),
    mul_nonneg (sq_nonneg ((N:ℝ)*(i+1))) hε.le]

theorem Billed.add (h : Billed N R P A) (hc : Covers P m S Q)
    (hm : 0 < m) (hs : 2*S ≤ m) (hd : 0 < D) (hn : N=m*D) (hr : R=S*D) :
    Billed N (2*R) P (fun M r => A M r + tariff m S Q M r) := by
  intro ε hε
  have ht : Tendsto (fun i => D*(i+1)) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_id
    intro i
    change i ≤ D*(i+1)
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left (i+1) hd)
  filter_upwards [h _ (half_pos hε),ht.eventually (hc.annulus hm hs (half_pos hε))]
    with i hi hu M r F he hv hg
  have h₁ := hi M r F he hv hg
  have hl : N*(i+1) = m*(D*(i+1)) := by rw [hn,mul_assoc]
  rw [hl] at hg
  have h₂ := hu M r F he hv hg
  rw [← mul_assoc S D,← hr,← mul_assoc (2*S) D,mul_assoc 2 S,← hr] at h₂
  rw [hl,Nat.cast_mul] at h₁ ⊢
  linarith only [h₁,h₂]

end XY.Square.Bands
