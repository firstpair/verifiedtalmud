import VerifiedTalmud.Catalog

namespace Talmud.WineInspectionCycle
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 3:8:5.
MODELING: Count completed inspections at regular annual or three-year intervals in Crispus’s question over whole three-year cycles, excluding an initial test. -/

def alternatives (p : Person) (cycles : Nat) (annual : Nat) (triennial : Nat) := p=«rebbi-crispus» ∧ annual=3*cycles ∧ triennial=cycles

theorem difference (cycles : Nat) (annual : Nat) (triennial : Nat) : alternatives «rebbi-crispus» cycles annual triennial → annual-triennial=2*cycles := by
  unfold alternatives at *
  grind

theorem identifyingSchedule (cycles : Nat) (annual : Nat) (triennial : Nat) : alternatives «rebbi-crispus» cycles annual triennial → (triennial<annual ↔ 0<cycles) := by
  unfold alternatives at *
  grind

end Talmud.WineInspectionCycle
