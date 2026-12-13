import VerifiedTalmud.Catalog

namespace Talmud.OathChronology
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 7:1:7.
MODELING: Distinguish consumption before the oath in the cited Mishnah from Huna’s proposed later consumption. Proof denotes a later evidentiary date. -/

def earlier (oath : Nat) (consumption : Nat) := consumption<oath

def later (p : Person) (oath : Nat) (consumption : Nat) := p=«rav-huna» ∧ oath<consumption

theorem exclusiveDates (oath : Nat) (consumption : Nat) : oath≠consumption → (earlier oath consumption ↔ ¬later «rav-huna» oath consumption) := by
  unfold earlier later at *
  grind

theorem proofInterval (oath : Nat) (consumption : Nat) (proof : Nat) : later «rav-huna» oath consumption → consumption<proof → proof≥oath+2 := by
  unfold later at *
  grind

end Talmud.OathChronology
