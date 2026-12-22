module

public import XXZ.BandAverage

/-!
# High-energy spectral weight and the two signs of its stable insertion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Band

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H : Op X} {v w : Wave X}
  {a b c r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}
variable {ι : Type} {F : Filter ι} {l : Road F p} {d : Clock l} {α β γ : Vecs l}
  {P Q : Ops l} {j₁ j₂ : Pts l} {N : ι → ℕ}

def leak (d : Clock l) (P : Ops l) : ProbeValue l := fun i v =>
  mass (P i *ᵥ v) - Pulse.val (P i *ᵥ v) (d.fast i)

theorem leak_nn (d : Clock l) (P : Ops l) (i v) : 0 ≤ leak d P i v := by
  exact sub_nonneg.mpr ((Pulse.val_norm ..).trans
    (mul_le_of_le_one_left (mass_nonneg _) (d.fast_norm i)))

theorem leak_le (d : Clock l) (P : Ops l) (i v) : leak d P i v ≤ mass (P i *ᵥ v) := by
  exact sub_le_self _ ((mass_nonneg _).trans (cold_higher _ _ (inv_pos.mpr (d.pos i)).le))

theorem response_eq (h : A.IsHermitian) (B : Op X) (v : Wave X) :
    Pulse.val v (response A B) = mass (A *ᵥ v) - Pulse.val (A *ᵥ v) B := by
  have hh := Pulse.val_post v A (1-B)
  rw [h.eq,Pulse.val_sub,Pulse.val_one] at hh
  exact hh

theorem leak_code (d : Clock l) (hp : Bound l P) (hh : ∀ i, (P i).IsHermitian)
    (h : ∀ i, Active (P i)) : Code d (leak d P) :=
  (code_pulse d hp (Eventually.of_forall h)).eq
    (Eventually.of_forall fun i v => response_eq (hh i) _ v)

theorem neg_leak_code (d : Clock l) (hp : Bound l P) (hh : ∀ i, (P i).IsHermitian)
    (h : ∀ i, Active (Complex.I • P i)) : Code d (fun i v => -leak d P i v) := by
  have hb : Bound l (fun i => Complex.I • P i) := by
    obtain ⟨a,ha⟩ := hp
    exact ⟨a,by simpa only [norm_smul,Complex.norm_I,one_mul]⟩
  apply (code_pulse d hb (Eventually.of_forall h)).eq
  filter_upwards with i v
  have he : response (Complex.I • P i) (d.fast i) = (-1:ℝ) • response (P i) (d.fast i) := by
    simp only [Kick.response,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_one_smul]
  rw [he,Pulse.val_scale,neg_one_mul,response_eq (hh i)]
  rfl

theorem leak_cost (d : Clock l) (P : Ops l) (i v) :
    mass (d.fast i *ᵥ (P i *ᵥ v) - P i *ᵥ v) ≤ 2*leak d P i v := by
  let u := P i *ᵥ v
  let w := d.fast i *ᵥ u
  have hh : mass (w-u) = mass w + mass u - 2*(br u w).re := by
    have h := congrArg Complex.re (br_self (w-u))
    rw [sub_br,br_sub,br_sub,br_self,br_self,br_flip w u] at h
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at h
    linarith
  change mass (w-u) ≤ 2*(mass u - (ev u (d.fast i)).re)
  rw [← br_ev,hh]
  have hm : mass w ≤ mass u := mass_short _ (d.fast_norm i)
  change _ ≤ 2*(mass u - (br u w).re)
  linarith

end XY.Square.Band
