module

public import XXZ.BandsAssemble

/-!
# Uniform estimates over the allowed moving moment data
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

def Under (f : ℕ → Bill) (Q : Bill) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ M r, Eligible M → r ∈ Set.Icc (1/2:ℝ) 3 →
    f n M r ≤ Q M r + ε

variable {F₁ F₂ : ℕ → Bill} {B₁ B₂ : Bill}

theorem Under.weaken (h : Under F₁ B₁)
    (hb : ∀ M r, Eligible M → r ∈ Set.Icc (1/2:ℝ) 3 → B₁ M r ≤ B₂ M r) :
    Under F₁ B₂ := by
  intro ε hε
  filter_upwards [h ε hε] with n hn M r hm hr
  exact (hn M r hm hr).trans (add_le_add_left (hb M r hm hr) _)

theorem Under.minor (h : Under F₁ B₁)
    (hf : ∀ᶠ n in atTop, ∀ M r, Eligible M → r ∈ Set.Icc (1/2:ℝ) 3 → F₂ n M r ≤ F₁ n M r) :
    Under F₂ B₁ := by
  intro ε hε
  filter_upwards [h ε hε,hf] with n hn hh M r hm hr
  exact (hh M r hm hr).trans (hn M r hm hr)

theorem Under.add (h₁ : Under F₁ B₁) (h₂ : Under F₂ B₂) :
    Under (fun n M r => F₁ n M r + F₂ n M r) (fun M r => B₁ M r + B₂ M r) := by
  intro ε hε
  filter_upwards [h₁ _ (half_pos hε),h₂ _ (half_pos hε)] with n h k M r hm hr
  linarith only [h M r hm hr,k M r hm hr]

theorem Under.sum {ι : Type} {S : Finset ι} {f : ι → ℕ → Bill} {q : ι → Bill}
    (h : ∀ i ∈ S, Under (f i) (q i)) :
    Under (fun n M r => ∑ i ∈ S, f i n M r) (fun M r => ∑ i ∈ S, q i M r) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ε hε
    exact Eventually.of_forall fun n M r _ _ => by simp [hε.le]
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Under.mul (h : Under F₁ B₁) (ha : 0 ≤ a) :
    Under (fun n M r => a * F₁ n M r) (fun M r => a * B₁ M r) := by
  rcases ha.eq_or_lt with e | hp
  · subst a
    intro ε hε
    exact Eventually.of_forall fun n M r _ _ => by simp [hε.le]
  intro ε hε
  filter_upwards [h _ (div_pos hε hp)] with n hn M r hm hr
  have hh := mul_le_mul_of_nonneg_left (hn M r hm hr) ha
  rwa [mul_add,mul_div_cancel₀ _ hp.ne'] at hh

theorem Under.comp (h : Under F₁ B₁) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Under (fun i => F₁ (s i)) B₁ :=
  fun ε he => hs.eventually (h ε he)

theorem Under.coeff {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 a))
    {Q : Bill} (hq : ∀ M r, Eligible M → r ∈ Set.Icc (1/2:ℝ) 3 → |Q M r| ≤ C) :
    Under (fun n M r => g n * Q M r) (fun M r => a * Q M r) := by
  intro ε hε
  have he : Tendsto (fun n => |g n - a| * C) atTop (𝓝 0) := by
    simpa using (hg.sub (tendsto_const_nhds (x:=a))).abs.mul_const C
  filter_upwards [he.eventually (gt_mem_nhds hε)] with n h M r hm hr
  rw [← sub_le_iff_le_add',← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hq M r hm hr) (abs_nonneg _)).trans h.le

end XY.Square.Bands
