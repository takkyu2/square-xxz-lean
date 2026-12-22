module

public import XXZ.PrismReceipt
public import XXZ.Atlas.Balance
public import XXZ.Atlas.Bound

/-!
# Retaining the anisotropic correction to the isotropic witness
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

open Atlas Atlas.Singlet

set_option maxRecDepth 16384
set_option maxHeartbeats 200000000

def probes : List Equation := (List.append (List.append (List.append (List.append (List.append listContact0 (List.append listContact48 listContact96)) (List.append (List.append listContact144 listContact192) (List.append listContact240 listContact288))) (List.append (List.append (List.append listContact336 listContact384) (List.append listContact432 listContact480)) (List.append (List.append listContact528 listContact576) (List.append listContact624 listContact672)))) (List.append (List.append (List.append (List.append listContact720 listContact768) (List.append listContact816 listContact864)) (List.append (List.append listContact912 listContact960) (List.append listContact1008 listContact1056))) (List.append (List.append (List.append listContact1104 listContact1152) (List.append listContact1200 listContact1248)) (List.append (List.append listContact1296 listContact1344) (List.append listContact1392 listContact1440))))) (List.append (List.append (List.append (List.append (List.append listContact1488 listContact1536) (List.append listContact1584 listContact1632)) (List.append (List.append listContact1680 listContact1728) (List.append listContact1776 listContact1824))) (List.append (List.append (List.append listContact1872 listContact1920) (List.append listContact1968 listContact2016)) (List.append (List.append listContact2064 listContact2112) (List.append listContact2160 listContact2208)))) (List.append (List.append (List.append (List.append listContact2256 listContact2304) (List.append listContact2352 listContact2400)) (List.append (List.append listContact2448 listContact2496) (List.append listContact2544 listContact2592))) (List.append (List.append (List.append listContact2640 listContact2688) (List.append listContact2736 listContact2784)) (List.append (List.append listContact2832 listContact2880) (List.append listContact2928 listContact2976))))))

theorem liable : Liable codes pageCount allLines probes :=
  (Liable.add (Liable.add (Liable.add (Liable.add (Liable.add (on_account chkContact0)
  (Liable.add (on_account chkContact48)
  (on_account chkContact96)))
  (Liable.add (Liable.add (on_account chkContact144)
  (on_account chkContact192))
  (Liable.add (on_account chkContact240)
  (on_account chkContact288))))
  (Liable.add (Liable.add (Liable.add (on_account chkContact336)
  (on_account chkContact384))
  (Liable.add (on_account chkContact432)
  (on_account chkContact480)))
  (Liable.add (Liable.add (on_account chkContact528)
  (on_account chkContact576))
  (Liable.add (on_account chkContact624)
  (on_account chkContact672)))))
  (Liable.add (Liable.add (Liable.add (Liable.add (on_account chkContact720)
  (on_account chkContact768))
  (Liable.add (on_account chkContact816)
  (on_account chkContact864)))
  (Liable.add (Liable.add (on_account chkContact912)
  (on_account chkContact960))
  (Liable.add (on_account chkContact1008)
  (on_account chkContact1056))))
  (Liable.add (Liable.add (Liable.add (on_account chkContact1104)
  (on_account chkContact1152))
  (Liable.add (on_account chkContact1200)
  (on_account chkContact1248)))
  (Liable.add (Liable.add (on_account chkContact1296)
  (on_account chkContact1344))
  (Liable.add (on_account chkContact1392)
  (on_account chkContact1440))))))
  (Liable.add (Liable.add (Liable.add (Liable.add (Liable.add (on_account chkContact1488)
  (on_account chkContact1536))
  (Liable.add (on_account chkContact1584)
  (on_account chkContact1632)))
  (Liable.add (Liable.add (on_account chkContact1680)
  (on_account chkContact1728))
  (Liable.add (on_account chkContact1776)
  (on_account chkContact1824))))
  (Liable.add (Liable.add (Liable.add (on_account chkContact1872)
  (on_account chkContact1920))
  (Liable.add (on_account chkContact1968)
  (on_account chkContact2016)))
  (Liable.add (Liable.add (on_account chkContact2064)
  (on_account chkContact2112))
  (Liable.add (on_account chkContact2160)
  (on_account chkContact2208)))))
  (Liable.add (Liable.add (Liable.add (Liable.add (on_account chkContact2256)
  (on_account chkContact2304))
  (Liable.add (on_account chkContact2352)
  (on_account chkContact2400)))
  (Liable.add (Liable.add (on_account chkContact2448)
  (on_account chkContact2496))
  (Liable.add (on_account chkContact2544)
  (on_account chkContact2592))))
  (Liable.add (Liable.add (Liable.add (on_account chkContact2640)
  (on_account chkContact2688))
  (Liable.add (on_account chkContact2736)
  (on_account chkContact2784)))
  (Liable.add (Liable.add (on_account chkContact2832)
  (on_account chkContact2880))
  (Liable.add (on_account chkContact2928)
  (on_account chkContact2976)))))))


theorem freeScalar : Liable codes pageCount gainScalar [] :=
  no_cost (square_all certScalar okScalarR0to21 okScalarR0to21Square)

theorem freeVector : Liable codes pageCount gainVector [] :=
  no_cost (square_all certVector okVectorR0to43 okVectorR0to43Square)

theorem freeWall : Liable codes pageCount gainWall [] :=
  no_cost (square_all certWall okWallR0to3 okWallR0to3Square)

theorem freeStrip : Liable codes pageCount gainStrip [] :=
  no_cost (square_all certStrip okStripR0to6 okStripR0to6Square)

theorem valid_sum : Liable codes pageCount revenue probes :=
  (freeScalar.add freeVector).add (freeWall.add (freeStrip.add liable))

theorem charge_sum :
    Dots.total probes price = 162034816458435404159539740672 := by
  decide +kernel

end XY.Square.Dots.Prism
