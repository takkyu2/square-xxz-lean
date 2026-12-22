module

public import XXZ.BandsLeft

/-!
# Quadratic reflection tests for the signed even moments and the resolvent
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open SwapTail
open Mirror Dots

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {n m : ℕ} {x y z i j : Site L} {A B : Op (Site L)}
  {ι : Type} [Fintype ι] {a : ι → Cell} {s : ι → ℝ}

def form (s : ι → ℝ) (W : ι → ι → ℝ) := ∑ i, ∑ j, s i*s j*W i j

def checkRP (hg : Ground t K (2*K) L ψ) (q : Bool) (a : ι → Cell)
    (s : ι → ℝ) (f : ℝ → ℝ) :=
  form s (fun i j => two hg q f (project L (a i)) (project L (wall (a j))))

def packet (s : ι → ℝ) (F : ι → Op X) := ∑ i, (s i:ℂ) • F i

theorem pack_twins {I : Type} [Fintype I] {d : Cut X I} {F G : ι → Op X}
    (h : ∀ i, Twins d (F i) (G i)) (s : ι → ℝ) :
    Twins d (packet s F) (packet s G) := by
  have aux (t : Finset ι) : Twins d (∑ i ∈ t, (s i:ℂ) • F i) (∑ i ∈ t, (s i:ℂ) • G i) := by
    induction t using Finset.induction_on with
    | empty => simpa using Twins.zero d
    | @insert i t hi ih =>
      simpa only [sum_insert hi,Complex.conj_ofReal] using ((h i).smul (s i)).add ih
  exact aux _

theorem packet_eval (s : ι → ℝ) (F G : ι → Op X) (v : Wave X) :
    (ev v (packet s F * packet s G)).re = form s (fun i j => (ev v (F i * G j)).re) := by
  unfold packet form
  simp only [sum_mul,mul_sum,ev_sum,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_mul,Matrix.mul_smul,ev_smul,Complex.re_ofReal_mul]
  ring

theorem static_entry (hg : Ground t K (2*K) L ψ) (q : Bool) (i j : Site L) (n : ℕ) :
    (ev ψ (chain t K q i n * chain t K q j n)).re =
      (-1:ℝ)^n * two hg q (fun x => x^(2*n)) i j := by
  rw [two_mul n,product,chain_adj,Matrix.smul_mul,ev_smul,
    show (-1:ℂ)^n = ((-1:ℝ)^n:ℝ) by push_cast; rfl,
    Complex.re_ofReal_mul,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

theorem even_rp (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) (q : Bool) (ha : ∀ i, Inside L n (a i)) (s : ι → ℝ) :
    0 ≤ (-1:ℝ)^n * checkRP hg q a s (fun x => x^(2*n)) := by
  let F (i) := chain t K q (project L (a i)) n
  let G (i) := chain t K q (project L (wall (a i))) n
  have hh := Poles.static hl ht hk hg
    (pack_twins (F:=F) (G:=G) (fun i => chain_twins hl ht.le hk.le (ha i) q) s)
  rw [packet_eval] at hh
  simp only [F,G,static_entry hg,form] at hh
  simp only [checkRP,form,mul_sum,mul_left_comm ((-1:ℝ)^n)]
  exact hh

theorem filter_rp (hl : Even (L+3)) (ht : 0 < t) (hk : 0 < K)
    (hg : Ground t K (2*K) L ψ) (q : Bool) (hu : 0 < u)
    (ha : ∀ i, Inside L 0 (a i)) (s : ι → ℝ) :
    0 ≤ checkRP hg q a s (Lines.kernel u) := by
  let F (i) := axis q (project L (a i))
  let G (i) := axis q (project L (wall (a i)))
  have hh := Poles.dynamic hl ht hk hg hu
    (pack_twins (F:=F) (G:=G) (fun i => axis_twins hl (ha i) q) s)
  rw [← Matrix.mul_assoc,show packet s G * filterOp (liftCost t K ψ) u =
    packet s (fun i => G i * filterOp (liftCost t K ψ) u) by
      simp only [packet,sum_mul,Matrix.smul_mul],packet_eval] at hh
  have he (i j) : two hg q (Lines.kernel u) (project L (a i)) (project L (wall (a j))) =
      (ev ψ (G j * filterOp (liftCost t K ψ) u * F i)).re := by
    rw [swapped,two,atOp,← resolve_filter hg.positive.isHermitian hu]
    rfl
  simp only [checkRP,he,form]
  rw [sum_comm]
  simpa only [form,mul_comm (s _) (s _)] using hh

end XY.Square.Bands
