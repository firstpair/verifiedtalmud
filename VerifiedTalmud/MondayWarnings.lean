import VerifiedTalmud.Catalog

namespace Talmud.MondayWarnings
open Catalog

/- SOURCE: Moed Katan 16a:12.
MODELING: Huna bar Hinana transmits Hisda’s Monday, Thursday, Monday schedule. Take consecutive named days for the monetary case, without applying it to the immediate exception. -/

def schedule (p : Person) (start : Nat) (middle : Nat) (last : Nat) := p=«rav-huna-b-chinana» ∧ middle=start+3 ∧ last=middle+4

theorem elapsedWeek (start : Nat) (middle : Nat) (last : Nat) : schedule «rav-huna-b-chinana» start middle last → last=start+7 := by
  unfold schedule at *
  grind

theorem uniqueMidpoint (start : Nat) (middle : Nat) (last : Nat) (other : Nat) : schedule «rav-huna-b-chinana» start middle last → schedule «rav-huna-b-chinana» start other last → middle=other := by
  unfold schedule at *
  grind

end Talmud.MondayWarnings
