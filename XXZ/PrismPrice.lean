module

public import XXZ.PrismPoint

/-!
# A single anisotropic spectral test with a freely chosen nonnegative corner square
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Ledger Factor Spins

variable {q : Bool} {r s a b : ℝ} {f g : World → ℝ} {hK : 0 < K}

def income (C : Chart) (v : Ledger.Note) (a r s : ℝ) (w : World) :=
  margin C (Ledger.unroll v.1) (channel w (ratio w) a) -
  corner (channel w (ratio w) a) r s -
  chargeAt v (1-a+a/ratio w)

theorem face_value (v : Ledger.Note) (C : Chart) (a r s : ℝ) (hK : 0 < K)
    (hq : Quiet C) (hu : K ≤ 2) (ha : a ∈ Set.Icc (0:ℝ) 1) (hl : Even (L+3)) (hL : Fits L) :
    let w := groundAt hK L hl
    income C v a r s w ≤ Bands.total (program C) w.hg a -
      finalBill v (moments w.hg a) (1-a+a/K) := by
  intro w
  have hg : Ground (1/2) K (2*K) L w.ψ := w.hg
  have h : Eligible (moments hg a) := fun z i j => mixed_bound hK.le hu hg ha z i j
  have hm := margin_le_at v (1-a+a/K) h C
  have he := corner_nonneg hl (by norm_num) hL hg ha r s
  have hk : ratio w = K := by rw [ratio,show w.t=1/2 from rfl]; norm_num; rfl
  rw [income,channel_eq w rfl,hk,even_total hq]
  exact le_trans (sub_le_sub_right (sub_le_self _ he) _) hm

theorem quote {C T : Chart} {v : Ledger.Note} (hk : 1/3 ≤ K) (hu : K ≤ 2)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hq : mainAxis q (1/2) K) (hr : Quiet T)
    (hb : Rays.Backs C T) (hn : 0 < strength (program C))
    (hp : Bands.Pays Bank (program C) (finalBill v)) (r s : ℝ) :
    Claim hK q (strength (program C)) (income T v a r s) := by
  intro ε hε
  have hN : 2 ≤ Bank := by decide
  have ht := here_cofinal hN
  have ht' : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [hp ε hε,ht.eventually (hb.price_le ht' hK ha),ht.eventually fits_large]
    with i hv hq' hL
  have hl := here_even hN i
  have hside := here_side hN i
  let w := selected hK i
  have hg : Ground (1/2) K (2*K) (here Bank i) w.ψ := w.hg
  let G := deposit (here Bank i) (off (screen (program C)) (blended hg a))
  have hv' := hv (moments hg a) (1-a+a/K) G (fun z j l => mixed_bound hK.le hu hg ha z j l)
    (mix_cost_range hk hu ha) (to_grid hside _ _ (fun p => Bands.torus hl hL hk hu hg p ha))
  have hvv : 4*((Bank*(i+1):ℕ):ℝ)^2 = volume (here Bank i) := by
    rw [volume_eq,← Nat.cast_ofNat (R:=ℝ) (n:=3),← Nat.cast_add,hside]
    push_cast
    ring
  unfold G at hv'
  rw [match_total hl ht' hg a _ hside,hvv] at hv'
  have hv₁ : income T v a r s w ≤ Bands.total (program C) hg a -
      finalBill v (moments hg a) (1-a+a/K) :=
    (face_value v T a r s hK hr hu ha hl hL).trans (sub_le_sub (hq' hl hg) le_rfl)
  have hv₂ := mul_le_mul_of_nonneg_left (peak_axis hl ht' hK hg ha hq) hn.le
  change income T v a r s w ≤ strength (program C) * (spectrum hg q 0 1 / volume (here Bank i)) + ε
  rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ (volume_pos _)]
  linarith only [hv',hv₂,mul_le_mul_of_nonneg_left hv₁ (volume_pos (here Bank i)).le]

end XY.Square.Dots.Prism
