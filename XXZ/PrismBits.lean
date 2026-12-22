module

public import XXZ.PrismString

/-!
# Empty masks, single letters, adjoints and unit expectation bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z u v : ℕ} {p : ℕ → Cell}

theorem ribbons (w p n a) (hx : ∀ i < n, x.testBit i = false) : ribbon w p n a x = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ribbon_next,hx n (Nat.lt_succ_self _),tooth,ih (fun i h => hx i (by omega))]
    exact Matrix.one_mul _

theorem ribbon_zero (w p n a) : ribbon w p n a 0 = 1 :=
  ribbons w p n a (by simp)

theorem empty (w p) : string w p (0,0) = 1 := by
  simp only [string,ribbon_zero,one_mul]

theorem single (w p n a i) (hi : i < n) :
    ribbon w p n a (2^i) = ink w (p i) a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [ribbon_next,Nat.testBit_two_pow]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · rw [ribbons w p i a (x:=2^i) (fun j hj => by simp [hj.ne'])]
      simp [tooth]
    rw [ih h]
    simp [h.ne,tooth]

def singleBit (n : ℕ) : Dye → Mask
  | .x => (Nat.shiftLeft 1 n,0)
  | .y => (Nat.shiftLeft 1 n,Nat.shiftLeft 1 n)
  | .z => (0,Nat.shiftLeft 1 n)

def offset : Dye → ℕ
  | .y => 1
  | _ => 0

theorem single_bit (w p a) (hn : n < 1024) :
    ink w (p n) a = Complex.I ^ offset a • string w p (singleBit n a) := by
  have he : Nat.shiftLeft 1 n = 2^n := by change (1:ℕ) <<< n = _; rw [Nat.shiftLeft_eq,one_mul]
  cases a <;> simp only [singleBit,string,he,ribbon_zero,single _ _ _ _ _ hn,one_mul,mul_one,
    offset,pow_zero,pow_one,one_smul]
  rw [ink,ink,ink,Dots.times _ .x .z (by decide)]
  simp [Dots.direct,Dots.third,smul_smul,Complex.I_mul_I]

theorem adj_ribbon (hp : Function.Injective p) (n a x) :
    ∀ᶠ w in large, (ribbon w p n a x)ᴴ = ribbon w p n a x := by
  induction n with
  | zero => simp [ribbon,slots,place,run]
  | succ n ih =>
    filter_upwards [ih,miss hp n a a x (Nat.testBit x n)] with w hw ht
    have hh : (tooth w p n a (x.testBit n))ᴴ = tooth w p n a (x.testBit n) := by
      cases x.testBit n <;> simp [tooth,ink,herm]
    rw [ribbon_next,conjTranspose_mul,hh,hw,ht.eq]

theorem adj (hp : Function.Injective p) (u : Mask) :
    ∀ᶠ w in large, (string w p u)ᴴ = (twistSign u u:ℂ) • string w p u := by
  filter_upwards [adj_ribbon hp 1024 .x u.1,adj_ribbon hp 1024 .z u.2,
    ribbon_ZX hp 1024 u.2 u.1] with w hx hz hm
  rw [string,conjTranspose_mul,hz,hx,hm,twistSign,sign_eq]
  rfl

theorem norm (w p) (u : Mask) : ‖ev w.ψ (string w p u)‖ ≤ 1 := by
  rw [string,ribbon,ribbon,← run_append]
  exact run_norm _ _

end XY.Square.Dots.Prism
