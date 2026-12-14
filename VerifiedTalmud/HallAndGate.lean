import VerifiedTalmud.Catalog

namespace Talmud.HallAndGate
open Catalog

/- SOURCE: Eruvin 2b:9–11.
MODELING: Compare forty from the hall with the reported admission through fifty under Yehuda. Treat a hundred as rhetorical as the discussion suggests. -/

def hall (height : Nat) := height≤40

def reported (p : Person) (height : Nat) := p=«rabbi-yehudah-b-ilai» ∧ height≤50

theorem witnessesBeyondTheHall (height : Nat) : reported «rabbi-yehudah-b-ilai» height ∧ ¬hall height ↔ 41≤height ∧ height≤50 := by
  unfold hall reported at *
  grind

theorem reductionLimit (height : Nat) : reported «rabbi-yehudah-b-ilai» height ↔ hall (height-10) := by
  unfold hall reported at *
  grind

end Talmud.HallAndGate
