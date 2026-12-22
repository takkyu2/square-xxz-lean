module

public import XXZ.RadiusFirst

/-!
# Each first-violation limit has a modulus of voltage continuity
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
variable {l : Path p} {w : Index → Cell} {R : ℕ → ℕ}

theorem shift_signal (d : Regime U p) (x : Network.Point d) (w : ι → Cell) (t a : ℝ) :
    Network.signal d (Network.pair (fun i => x i + project _ (w i)) x) t a =
      Network.signal d (marks d w) t a := by
  have hh := sym_price d (marks d w) (fun i => Equiv.addLeft (x i)) (fun _ => shift_sym _)
  have he : (fun i => (Equiv.addLeft (x i)) ∘ marks d w i) =
      Network.pair (d:=d) (fun i => x i + project _ (w i)) x := by
    funext i b
    cases b <;> simp [Network.pair,marks,ends]
  simp only [Network.signal,Network.gain,hh,he]

theorem First.small (h : First l R t c m w) (ht : Network.Test p t c) (ha : 0 < a) (ha' : 1 ≤ a)
    (hk : 1 < k) (hp : a^(m+1) ≤ k) (v : Index → Cell)
    (hv : ∀ᶠ i in (outer : Filter Index), Reach.span (v i) ≤ R i / (2*k)) :
    Network.signal l.env (marks l.env v) t a ≤ a*c*t^2 := by
  have hu : (2*a + Network.signal l.env (marks l.env v) t a) * magnetization p ≤
      a*threshold p t c := by
    apply le_of_tendsto (probe_limit l.env l.domain.mag v ha t)
    filter_upwards [hv,(h.far ht).eventually (eventually_ge_atTop (2*k))] with i hi he
    exact mul_le_mul_of_nonneg_left ((h.record i).smaller hk ha' hp he (v i) hi).le ha.le
  rw [threshold,← mul_assoc] at hu
  linarith only [le_of_mul_le_mul_right hu l.domain.mag]

theorem span_div {x y : ℤ} (hk : 1 < k)
    (h : (↑(2*k:ℕ):ℤ) * |x| ≤ n ∧ (↑(2*k:ℕ):ℤ) * |y| ≤ n) :
    Reach.span (x,y) ≤ n/(2*k) := by
  rw [Reach.span,max_le_iff]
  have hh : 0 < 2*k := by omega
  rw [Nat.le_div_iff_mul_le hh,Nat.le_div_iff_mul_le hh]
  simp only [← Int.natCast_natAbs] at h
  rw [Nat.mul_comm,Nat.mul_comm y.natAbs]
  exact_mod_cast h

theorem First.local_control (h : First l R t c m w) (ht : Network.Test p t c) :
    Mesh.Local l.env (fun i => R i) := by
  intro ε he
  let a := max 1 (8/ε^2)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (a^(m+1)))
  have hk' : 1 < k := by exact_mod_cast (show (1:ℝ) < k from (le_max_left ..).trans_lt hk)
  refine ⟨2*k,by omega,?_⟩
  intro x u v hv V C hV
  have hu := h.small ht ha (le_max_left ..) hk' ((le_max_right ..).trans hk.le) (fun i => (u i,v i))
    (hv.mono fun _ hi => span_div hk' hi)
  rw [← shift_signal _ x] at hu
  have hh := ht.weak_drop l.prepared l.domain.mag _ ha hu hV
  replace hh := (mul_le_mul_of_nonneg_right (show 8/ε^2 ≤ a from le_max_right ..)
    (sq_nonneg _)).trans hh
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
  linarith only [hh]

end XY.Square.Radius
