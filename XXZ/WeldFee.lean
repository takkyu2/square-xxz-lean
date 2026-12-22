module

public import XXZ.WeldSkew

/-!
# A finite local certificate for each boundary cylinder
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld

open Matrix Finset Real
open scoped MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I] {H G N J : Matrix I I ℝ}

variable {X : Type} [AddCommGroup X] {f : Trial X} {h : ℕ} {u v : Tape X}
  {S : Finset X} {c t s : ℝ}

theorem weigh_add (t P Q p q : ℝ) :
    weigh t (P+p) (Q+q) = weigh t P Q + weigh t p q := by
  unfold weigh; ring

theorem weigh_mono {P Q p q : ℝ} (ht : 0 < t) (hp : P ≤ p) (hq : Q ≤ q) :
    weigh t P Q ≤ weigh t p q := by
  unfold weigh; gcongr

theorem cylinders (ht : 0 < t) {P Q : ℝ}
    (hp : ∑ x ∈ S, f.row h x ≤ P) (hq : ∑ x ∈ S, f.row h (x + u h) ≤ Q) :
    ∑ x ∈ S, weigh t (f.row h x) (f.row h (x + u h)) ≤ weigh t P Q := by
  simp only [weigh,← sum_div,sum_add_distrib,← mul_sum]
  exact weigh_mono ht hp hq

theorem floor_horizontal (ht : 0 < t) {a : X → ℝ}
    (ha : ∀ x ∈ S, |a x| ≤ f.entry h x u)
    (hw : ∑ x ∈ S, weigh t (f.row h x) (f.row h (x+u h)) ≤ c) (r : ℝ) :
    2*r*(∑ x ∈ S, a x) - r^2*c ≤ ∑ x ∈ S, f.cross h x u u := by
  refine le_trans ?_ (sum_le_sum fun x hx => Trial.horizontal_price ht (ha x hx) r)
  rw [sum_sub_distrib,← mul_sum,← mul_sum]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hw (sq_nonneg _))

def fee (s r c : ℝ) (H A B N K : Matrix I I ℝ) :=
  let J := adjust s A B K
  r * (s * trace (H*A) + trace (H*B) / s) -
    (r^2*c + trace (H * (Jᴴ*N*J)))/2

theorem floor_vertical (ht : 0 < t) (hs : 0 < s) (he : u h = v h)
    {L : X → Matrix I I ℝ} {A B K : Matrix I I ℝ}
    (hl : ∀ x ∈ S, (L x).PosSemidef)
    (ha : ∀ x ∈ S, |trace (L x * A)| ≤ f.entry h x u)
    (hb : ∀ x ∈ S, |trace (L x * B)| ≤ f.entry h x v)
    (hg : G.PosSemidef) (hn : N.PosSemidef) (hi : N * G = 1) (hk : Kᴴ = -K)
    (hd : ∀ x ∈ S, trace (L x * G) ≤ weigh t (f.row h x) (f.row h (x+u h)))
    (hw : ∑ x ∈ S, weigh t (f.row h x) (f.row h (x+u h)) ≤ c) (r : ℝ) :
    fee s r c (∑ x ∈ S, L x) A B N K ≤ 2 * ∑ x ∈ S, f.cross h x u v := by
  let J := adjust s A B K
  have hc (x) (hx : x ∈ S) : (s*trace (L x * A) - trace (L x * B)/s)^2 ≤
      weigh t (f.row h x) (f.row h (x+u h)) * trace (L x*(Jᴴ*N*J)) := by
    rw [← adjust_trace (hl x hx) s A B hk]
    exact schur (hl x hx) hg hn hi J (hd x hx)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum fun x hx => Trial.vertical_price ht hs he (ha x hx)
    (hb x hx) (adjust_nonneg (hl x hx) hn J) (hc x hx) r)
  rw [sum_sub_distrib,← sum_div,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,
    ← mul_sum,← sum_div,fee]
  simp only [Matrix.sum_mul,trace_sum]
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) le_rfl) (by norm_num))

theorem floor_vertical_optimal (ht : 0 < t) (hs : 0 < s) (he : u h = v h)
    {L : X → Matrix I I ℝ} {A B K : Matrix I I ℝ}
    (hl : ∀ x ∈ S, (L x).PosSemidef)
    (ha : ∀ x ∈ S, |trace (L x * A)| ≤ f.entry h x u)
    (hb : ∀ x ∈ S, |trace (L x * B)| ≤ f.entry h x v)
    (hg : G.PosSemidef) (hn : N.PosSemidef) (hi : N * G = 1) (hk : Kᴴ = -K)
    (hd : ∀ x ∈ S, trace (L x * G) ≤ weigh t (f.row h x) (f.row h (x+u h)))
    (hw : ∑ x ∈ S, weigh t (f.row h x) (f.row h (x+u h)) ≤ c) (hc : 0 < c) :
    let H := ∑ x ∈ S, L x
    let J := adjust s A B K
    ((s * trace (H*A) + trace (H*B) / s)^2/c - trace (H*(Jᴴ*N*J)))/2 ≤
      2 * ∑ x ∈ S, f.cross h x u v := by
  intro H J
  refine le_trans ?_ (floor_vertical ht hs he hl ha hb hg hn hi hk hd hw
    ((s * trace (H*A) + trace (H*B) / s)/c))
  simp only [fee,J,H]
  apply le_of_eq
  field_simp
  ring

end XY.Square.Weld
