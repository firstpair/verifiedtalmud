import VerifiedTalmud.Catalog

namespace Talmud.TwoMalkiyyas
open Catalog

/- SOURCE: Avodah Zarah 29a:14–15.
MODELING: Hanina's two lists have three rulings each. Under Pappa's alternative classification only the maidservant ruling moves from Malkiyyu to Malkiyya. Record the report through Pappa rather than merging the two similar names. -/

def transfer (p : Person) (firstCount : Nat) (secondCount : Nat) (reassigned : Nat) := p=«rav-pappa» ∧ reassigned=1 ∧ firstCount+reassigned=3 ∧ secondCount=3+reassigned

theorem inventoryPreserved (firstCount : Nat) (secondCount : Nat) (reassigned : Nat) : transfer «rav-pappa» firstCount secondCount reassigned → firstCount+secondCount=6 ∧ secondCount=2*firstCount := by
  unfold transfer at *
  grind

theorem reconstructingTheMove (firstCount : Nat) (secondCount : Nat) (reassigned : Nat) : firstCount+reassigned=3 → secondCount=3+reassigned → secondCount=2*firstCount → transfer «rav-pappa» firstCount secondCount reassigned := by
  unfold transfer at *
  grind

end Talmud.TwoMalkiyyas
