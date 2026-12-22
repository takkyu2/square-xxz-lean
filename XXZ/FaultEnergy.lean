module

public import XXZ.FaultSupport

/-!
# Absorption of excess walls and a charged lower bound with the leading hard-square cost
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)} {u w : Height (Edge L)} {p B m : ℝ} {s r q : ℝ} {v x : Coeff (Edge L)} {z : ℂ}

def direct (p B r s : ℝ) := p*r/4 + s*(48+6*B)

def surcharge (p r s : ℝ) := p*r/4 + 96*s⁻¹

structure Accuracy (p B r s q t h : ℝ) : Prop where
  pos : 0 < t
  large : 128*t ≤ h
  small : 0 < s
  nn : 0 ≤ r
  price : direct p B r s + remain B*(t/h) ≤ q/4
  absorb : t*(q/4 + 4*surcharge p r s) ≤ h

theorem Accuracy.lower (a : Accuracy p B r s q t h) (g : Gauge boundary w p B)
    (ha : HardBound L r) (hv : Solution boundary h t v)
    (hc : ∀ e, loadAt (paid w v) boundary e ≤ 32*(t/h))
    (hu : x ≠ 0) (he : x ᵥ* shifted boundary h t v = z • x)
    (hm : 0 < m) (hx : ∀ F, x F ≠ 0 → Represents F m) :
    (level h v).re + (h - q*t/4)*m ≤ z.re := by
  let u := amplitude w x
  have hz : x ∅ = 0 := by
    by_contra h
    have hd := distance_le (hx ∅ h)
    rw [card_empty,Nat.cast_zero] at hd
    linarith [Nat.cast_nonneg (α := ℝ) (loss (∅ : Index (Edge L))).card]
  have hd : damage u ≤ 4*(units u - m*lengthSq u) := by
    apply damage_le
    intro F hf
    apply hx
    intro h
    simp [u,amplitude,h] at hf
  have hu0 : u ∅ = 0 := by simp [u,amplitude,hz]
  have hs := g.bill_le (g.amp_nn x) hu0 a.nn ha a.small
  change bill (cash w (base boundary)) u ≤ direct p B r s*units u + surcharge p r s*damage u at hs
  have hp : 0 ≤ surcharge p r s := by
    have hr := a.nn
    have h1 := zero_le_one.trans g.half
    have h2 := a.small
    unfold surcharge
    positivity
  have h1 := (g.lower hv a.large hc he hz).trans (mul_le_mul_of_nonneg_left hs a.pos.le)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hp) a.pos.le
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a.price a.pos.le)
    (show 0 ≤ units u from sum_nonneg fun _ _ => by positivity)
  have h4 := mul_le_mul_of_nonneg_right a.absorb
    (show 0 ≤ units u - m*lengthSq u by linarith only [hd,damage_pos u])
  apply le_of_mul_le_mul_right _ (g.nz hu)
  change (_ - _) * units u + _ * lengthSq u ≤ _ at h1
  change _ * lengthSq u ≤ _ * lengthSq u
  linarith only [h1,h2,h3,h4]

theorem Accuracy.width_pos (a : Accuracy p B r s q t (K/2)) (hp : 0 ≤ p) :
    0 ≤ 2*K-q*t := by
  have hr := a.nn
  have hs := a.small
  have hu : 0 ≤ surcharge p r s := by unfold surcharge; positivity
  linarith only [a.absorb,mul_nonneg a.pos.le hu]

theorem Accuracy.left (a : Accuracy p B r s q t (K/2)) (g : Gauge boundary w p B)
    (ha : HardBound L r) (hL : Even (L+3)) (hh : 0 ≤ h) (hu : h ≤ 2*K-q*t) :
    boxPressure t K (2*K + -h) L = boxPressure t K (2*K) L + -h/2 := by
  refine le_antisymm ?_ (box_center_lower _ _ _ _)
  obtain ⟨ψ,n,hg,hn⟩ := sector_ground t K (2*K + -h) L
  obtain ⟨v,hv,hc⟩ := g.solution a.pos a.large
  apply le_of_mul_le_mul_right _ (volume_pos L)
  rcases lt_or_ge (n:ℝ) (volume L/2) with ht|ht
  · have hm := hg.modulus a.pos
    obtain ⟨hx,he⟩ := transfer_vector (v := v) (push_nonzero hg.1)
      (push_eigen (center_eigen hm hn.modulus))
    have hd : 0 < 4*(volume L/2-(n:ℝ)) := by linarith
    have hl := a.lower g ha hv hc hx he hd (represents hn.modulus v)
    rw [vacuum_exact hv hL,Complex.ofReal_re,Complex.ofReal_re] at hl
    rw [hm.pressure,div_mul_cancel₀ _ (volume_pos _).ne']
    linarith only [hl,mul_le_mul_of_nonneg_right hu hd.le]
  · have he := lower_box hv hg hn
    rw [vacuum_exact hv hL,Complex.ofReal_re] at he
    have hp : 0 ≤ 2*K-128*t := by linarith [hv.large,a.pos]
    linarith only [he,mul_nonneg hp (abs_nonneg ((n:ℝ)-volume L/2)),
      mul_le_mul_of_nonneg_left ht hh]

theorem Accuracy.gap (a : Accuracy p B r s q t (K/2)) (g : Gauge boundary w p B)
    (ha : HardBound L r) (hL : Even (L+3)) : ChargeGap t K L (2*K-q*t) := by
  apply (gap_iff _ _ _ (a.width_pos (zero_le_one.trans g.half))).mpr
  intro h hh
  have he := a.left g ha hL (abs_nonneg h) hh
  rcases le_total 0 h with hn|hn
  · rw [abs_of_nonneg hn] at he
    have hw := box_pressure_holes t K (2*K + -h) L
    rw [show 4*K-(2*K + -h) = 2*K+h by ring] at hw
    linarith
  · rwa [abs_of_nonpos hn,neg_neg] at he

end XY.Square.Walls
