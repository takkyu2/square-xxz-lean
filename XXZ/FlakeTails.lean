module

public import XXZ.FlakeReserve

/-!
# Exponential tails for both fully disseminated events
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Sleet

open Finset Facet Crown

variable {t K β a c C Z s u y : ℝ} {L R N : ℕ}
  {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
  {w f g : X → ℝ}

open Frost Disk Walls

variable [NeZero N] {ho : 2 ∣ L+3}

variable {γ ε H : ℝ} {n : ℕ}

variable {l : ℕ} {b m e : ℝ}

theorem Ladder.tails [NeZero n] (p : Ladder t K β C γ ε (rate b (side R l)) ho N R l)
    (h : Tempo β N n) {q : Layout L N} (hq : Fits q n (side R l))
    (hd : Detected t K β ε (rate b (side R l)) ho N R m)
    (hm : 0 < m) (he : 0 < e) (hu : 28*ε ≤ e^2) (hb : 0 < b)
    (hl : 2+1+l+1 ≤ β*rate b (side R l)/2) :
    q.Tails t K (dt N*β) m e (b/2*side R l) := by
  have hf := (p l le_rfl).phase
  have hw : ∀ v : Film L N, 0 ≤ Frost.law t K β N v := hf.weights
  have ha := p.finish h hq hd
  have hh := le_trans ha (reserve hb (Crown.moment_pos ..).le (h.count hq.place) hf.temp hl)
  constructor <;> rw [Layout.Full,time_total]
  · exact (event_mono hw (fun v hv => hu.trans (hq.low (ho:=ho) he v hv))).trans hh
  exact (event_mono hw (fun v hv => hu.trans (hq.high (ho:=ho) he hm v hv))).trans hh

end XY.Square.Sleet
