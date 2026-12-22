module

public import XXZ.BandsProgram

/-!
# Assembling the spatial and spectral estimates at a common cutoff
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
  {W : Screen} {F : Grid}

abbrev Bill := Moments → ℝ → ℝ

def Pays (N : ℕ) (P : Program) (Q : Bill) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ (M : Moments) (r : ℝ) (F : Grid),
    Eligible M → r ∈ Set.Icc (1/2:ℝ) 3 → OnGrid (N*(i+1)) (screen P) M r F →
    area (N*(i+1)) F ≤ 4*((N*(i+1):ℕ):ℝ)^2 * (Q M r + ε)

def Yields (K a b : ℝ) (P : Program) (Q : Bill) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, Even (L+3) →
    ∀ {ψ : Wave (Site L)} (hg : Ground (1/2) K (2*K) L ψ),
      b * strength P - ε + Q (moments hg a) (1-a+a/K) ≤ total P hg a

theorem detection (hN : 2 ≤ n) (hk : 1/3 ≤ K) (hu : K ≤ 2)
    (ha : a ∈ Set.Icc (0:ℝ) 1) {P : Program} {Q : Bill}
    (hp : 0 < strength P) (hs : Pays n P Q) (hb : Yields K a b P Q) :
    Detected (1/2) K a b := by
  have ht := here_cofinal hN
  refine ⟨here n,ht,here_even hN,fun c hc => ?_⟩
  let ε := (b-c)*strength P/2
  have he : 0 < ε := by unfold ε; have := sub_pos.mpr hc; positivity
  filter_upwards [hs ε he,ht.eventually (hb ε he),ht.eventually fits_large] with i hv hq hL ψ hg
  have hl := here_even hN i
  have hn := here_side hN i
  let G := deposit (here n i) (off (screen P) (blended hg a))
  have hv' := hv (moments hg a) (1-a+a/K) G (fun z j l => mixed_bound (by linarith) hu hg ha z j l)
    (mix_cost_range hk hu ha)
    (to_grid hn _ _ (fun p => torus hl hL hk hu hg p ha))
  have hvv : 4*((n*(i+1):ℕ):ℝ)^2 = volume (here n i) := by
    rw [volume_eq,← Nat.cast_ofNat (R:=ℝ) (n:=3),← Nat.cast_add,hn]
    push_cast
    ring
  unfold G at hv'
  rw [match_total hl (by norm_num) hg a P hn,hvv] at hv'
  apply le_of_mul_le_mul_left _ hp
  unfold ε at *
  linarith only [hv',mul_le_mul_of_nonneg_left (hq hl hg) (volume_pos (here n i)).le]

end XY.Square.Bands
