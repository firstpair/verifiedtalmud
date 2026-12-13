import VerifiedTalmud.Catalog

namespace Talmud.DawnFormulaScale
open Catalog

/- SOURCE: Yoma 28b:1–2.
MODELING: Use the English comparison of flash and rising brightness and the answer distinguishing hiring from working. Model announcement times on an ordered scale, conditionally assuming full eastern light is reached by hiring. -/

def levels (p : Person) (flash : Nat) (rise : Nat) (east : Nat) := p=Person.akiva ∧ flash<rise ∧ rise≤east

def timing (east : Nat) (hiring : Nat) (work : Nat) := east≤hiring ∧ hiring<work

theorem twoDistinctDelays (flash : Nat) (rise : Nat) (east : Nat) (hiring : Nat) (work : Nat) : levels Person.akiva flash rise east → timing east hiring work → rise<work ∧ flash<hiring := by
  unfold levels timing at *
  grind

theorem coincidentSignals (flash : Nat) (rise : Nat) (east : Nat) (hiring : Nat) (work : Nat) : levels Person.akiva flash rise east → timing east hiring work → (rise=hiring ↔ rise=east ∧ east=hiring) := by
  unfold levels timing at *
  grind

end Talmud.DawnFormulaScale
