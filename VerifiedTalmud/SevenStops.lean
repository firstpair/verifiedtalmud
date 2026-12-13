import VerifiedTalmud.Catalog

namespace Talmud.SevenStops
open Catalog

/- SOURCE: Bava Batra 100b:6.
MODELING: Judah’s earlier Judean custom counts completed standing and sitting rounds. -/

def sevenStops (p : Person) (done : Nat) (pending : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (7≤done+pending)

theorem criterion (done : Nat) (pending : Nat) : sevenStops «rabbi-yehudah-b-ilai» done pending ↔ 7-done≤pending := by
  unfold sevenStops at *
  grind

theorem consequence (done : Nat) (pending : Nat) (h : 0<pending) : sevenStops «rabbi-yehudah-b-ilai» (done+1) (pending-1) ↔ sevenStops «rabbi-yehudah-b-ilai» done pending := by
  unfold sevenStops at *
  grind

end Talmud.SevenStops
