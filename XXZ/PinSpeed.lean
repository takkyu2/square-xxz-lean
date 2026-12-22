module

public import XXZ.PinRate
public import XXZ.PinSqueeze

/-!
# The local source slope with varying Fock spaces
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pin

open Metric Ray Disk Upper Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {z w : ℂ} {x r s t a b c d C D E ε β u : ℝ}
  {F G : ℂ → ℂ}
variable {ι : Type*} {U : Ultrafilter ι} {Y : ι → Type} [∀ i, Fintype (Y i)]
  {H P Q : (i : ι) → Op (Y i)}

def speed (U : Ultrafilter ι) (H P : (i : ι) → Op (Y i)) :=
  slope U (fun i => rate (H i) (P i))

def Whole (U : Ultrafilter ι) (H : (i : ι) → Op (Y i)) :=
  ∀ᶠ i in (U : Filter ι), Base (H i)

def Tests (U : Ultrafilter ι) (P : (i : ι) → Op (Y i)) (a : ℝ) :=
  ∀ᶠ i in (U : Filter ι), Probe (P i) a

theorem Tests.add (hp : Tests U P a) (hq : Tests U Q b) : Tests U (P + Q) (a+b) :=
  (hp.and hq).mono fun _ hi => hi.1.add hi.2

theorem Tests.dir (hp : Tests U P a) (hq : Tests U Q b) (hx : 0 < x) :
    Tests U (fun i => direction (P i) (Q i) x) (x*a+x⁻¹*b) :=
  (hp.and hq).mono fun _ hi => dir_probe hi.1 hi.2 hx

theorem Whole.order (hh : Whole U H) (hp : Tests U P a) :
    Ordered U (fun i => rate (H i) (P i)) a :=
  (hh.and hp).mono fun _ hi => ⟨fun _ hs => rate_mem hi.1 hi.2 hs,rate_mono hi.1 hi.2⟩

theorem Whole.tend (hh : Whole U H) (hp : Tests U P a) :
    Tendsto (fun i => rate (H i.2) (P i.2) i.1) (stages U) (𝓝 (speed U H P)) :=
  (hh.order hp).limit

theorem Whole.subadd (hh : Whole U H) (hp : Tests U P a) (hq : Tests U Q b) :
    speed U H (P + Q) ≤ speed U H P + speed U H Q := by
  have he : (0:ℝ) < 2 := by norm_num
  apply le_of_tendsto_of_tendsto (hh.tend (hp.add hq))
    (((hh.order hp).tend_const he).add ((hh.order hq).tend_const he))
  filter_upwards [(stage_late U).eventually (hh.and (hp.and hq)),
    (stage_small U).eventually self_mem_nhdsWithin] with i hi hs
  exact rate_sub hi.1 hi.2.1 hi.2.2 hs

end XY.Square.Pin
