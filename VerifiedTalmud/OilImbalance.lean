import VerifiedTalmud.Catalog

namespace Talmud.OilImbalance
open Catalog

/- SOURCE: Menachot 22b:8.
MODELING: Judah treats mutual absorption between thick and thin mixtures as disruptive. Isolate the case of a positive net transfer of oil in common units. -/

def oilImbalance (p : Person) (thick : Nat) (thin : Nat) (moved : Nat) (afterThick : Nat) (afterThin : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (0<moved ∧ afterThick=thick+moved ∧ afterThin+moved=thin)

theorem criterion (thick : Nat) (thin : Nat) (moved : Nat) (afterThick : Nat) (afterThin : Nat) (h : oilImbalance «rabbi-yehudah-b-ilai» thick thin moved afterThick afterThin) : afterThick+afterThin=thick+thin ∧ thick<afterThick := by
  unfold oilImbalance at *
  grind

theorem consequence (thick : Nat) (thin : Nat) (moved : Nat) (afterThick : Nat) (afterThin : Nat) (h : oilImbalance «rabbi-yehudah-b-ilai» thick thin moved afterThick afterThin) : thin-afterThin=afterThick-thick := by
  unfold oilImbalance at *
  grind

end Talmud.OilImbalance
