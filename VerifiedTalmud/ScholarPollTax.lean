import VerifiedTalmud.Catalog

namespace Talmud.ScholarPollTax
open Catalog

/- SOURCE: Bava Batra 8a:2–5.
MODELING: Rav Yehuda distinguishes the three levies invoked by Nahman bar Yitzhak. Test the reported poll assessment separately from the other two components in nonnegative units. -/

def assessment (p : Person) (tribute : Nat) (poll : Nat) (property : Nat) (total : Nat) := p=«rav-yehudah-b-yechezkel» ∧ tribute+poll+property=total

theorem pollAlone (tribute : Nat) (poll : Nat) (property : Nat) (total : Nat) : assessment «rav-yehudah-b-yechezkel» tribute poll property total → poll>0 → total>0 := by
  unfold assessment at *
  grind

theorem exemptionScope (tribute : Nat) (poll : Nat) (property : Nat) (total : Nat) : assessment «rav-yehudah-b-yechezkel» tribute poll property total → (total-poll=0 ↔ tribute=0 ∧ property=0) := by
  unfold assessment at *
  grind

end Talmud.ScholarPollTax
