import VerifiedTalmud.Catalog

namespace Talmud.RepaidInstrument
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 1:7:3.
MODELING: Yohanan bars reuse of a discharged instrument even on its date. Distinguish legal disqualification from rarity of borrowing again that day. Time in successive events on one day. -/

def reuse (p : Person) (issue : Nat) (paid : Nat) (again : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (issue<paid ∧ paid<again)

theorem criterion (issue : Nat) (paid : Nat) (again : Nat) (h : reuse «rabbi-yochanan-b-napacha» issue paid again) : issue+2≤again := by
  unfold reuse at *
  grind

theorem consequence (issue : Nat) (paid : Nat) (again : Nat) (h : again=issue+2) : reuse «rabbi-yochanan-b-napacha» issue paid again ↔ paid=issue+1 := by
  unfold reuse at *
  grind

end Talmud.RepaidInstrument
