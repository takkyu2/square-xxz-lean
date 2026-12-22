module

public import XXZ.BandsCorner
public import XXZ.BandsFold

/-!
# Removing the Bragg point leaves an integrable singularity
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

structure Controls (w : Law) : Prop extends Limits w where
  pos : ∀ {f : ℝ → ℝ}, (∀ x, 0 ≤ x → 0 ≤ f x) → 0 ≤ w f

theorem controls (hl : Even (L+3)) (hk : 0 ≤ K) (hu : K ≤ 2)
    (hg : Ground (1/2) K (2*K) L ψ) (p : Site L) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    Controls (blended hg a p) :=
  ⟨limits hl hk hu hg p ha,fun h => blended_pos hg ha p h⟩

variable {w : Law}

theorem Controls.mono (h : Controls w) (hf : ∀ v, 0 ≤ v → f v ≤ g v) :
    w f ≤ w g := by
  have hh := h.pos (f:=g-f) fun v hv => sub_nonneg.mpr (hf v hv)
  rwa [map_sub,sub_nonneg] at hh

theorem Controls.second (h : Controls w) : w (fun x => x^2) ≤ 6281 := by
  have hh := h.mono (f:=(2:ℝ) • (fun x => x^2)) (g:=(fun x => x^1)+(fun x => x^3)) (by
    intro v hv
    change 2*v^2 ≤ v^1+v^3
    nlinarith only [mul_nonneg hv (sq_nonneg (v-1))])
  rw [map_smul,map_add,smul_eq_mul] at hh
  linarith only [hh,h.first,h.third]

theorem Controls.fourth (h : Controls w) : w (fun x => x^4) ≤ 5953664 := by
  have hh := h.mono (f:=(2:ℝ) • (fun x => x^4)) (g:=(fun x => x^3)+(fun x => x^5)) (by
    intro v hv
    change 2*v^4 ≤ v^3+v^5
    nlinarith only [mul_nonneg (pow_nonneg hv 3) (sq_nonneg (v-1))])
  rw [map_smul,map_add,smul_eq_mul] at hh
  linarith only [hh,h.third,h.fifth]

theorem Controls.pole (h : Controls w) (hu : 3/10 ≤ u) : w (Lines.kernel u) ≤ 200 := by
  have hh := h.mono (f:=Lines.kernel u) (g:=(100/9:ℝ) • (fun x => x^1)) (by
    intro v hv
    change v/(v^2+u^2) ≤ (100/9)*v^1
    have : 0 < u := by linarith
    rw [div_le_iff₀ (by positivity),pow_one]
    nlinarith only [mul_nonneg hv (sq_nonneg v),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hu 2) hv])
  rw [map_smul,smul_eq_mul] at hh
  linarith only [hh,h.first]

theorem Controls.root (h : Controls w) (hr : 0 < r) (hw : Capped w C)
    (hc : C ≤ 3/(8*r^2)) : w 1 ≤ 3/r := by
  have hh := hw.majorant (f:=1) (g:=(1/(16*r):ℝ) • (fun y => y^1)) (by positivity : 0 ≤ 4*r)
    (by
      intro v _
      change v*(1-1/(16*r)*v^1) ≤ 4*r
      field_simp
      nlinarith only [sq_nonneg (v-8*r)])
  rw [map_smul,smul_eq_mul] at hh
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left h.first (by positivity))
    (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 4*r))).trans ?_)
  field_simp
  linarith

theorem mix_cost_range (hk : 1/3 ≤ K) (hu : K ≤ 2) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    1 - a + a/K ∈ Set.Icc (1/2:ℝ) 3 := by
  have hh : 0 < K := by linarith
  rw [Set.mem_Icc,← sub_le_iff_le_add',le_div_iff₀ hh,← le_sub_iff_add_le',div_le_iff₀ hh]
  constructor <;> nlinarith [ha.1,ha.2]

end XY.Square.Bands
