import VerifiedTalmud.Catalog

namespace Talmud.PreservingOptions
open Catalog

/- SOURCE: Yevamot 11b:12–16.
MODELING: Use the rebuttal invoking Rav Yosef. Both candidates are personally eligible, but releasing one by halitza may remove a future opportunity for another person. Count only the opportunities relevant to that rationale, with losses bounded by the initial counts. -/

def preferFirst (p : Person) (firstOptions : Nat) (secondOptions : Nat) (firstLost : Nat) (secondLost : Nat) := p=«rav-yosef-b-chiyya» ∧ firstLost≤firstOptions ∧ secondLost≤secondOptions ∧ firstLost≤secondLost

def preserved (firstOptions : Nat) (secondOptions : Nat) (firstLost : Nat) := firstOptions-firstLost+secondOptions

def alternative (firstOptions : Nat) (secondOptions : Nat) (secondLost : Nat) := firstOptions+(secondOptions-secondLost)

theorem preservationTest (firstOptions : Nat) (secondOptions : Nat) (firstLost : Nat) (secondLost : Nat) : preferFirst «rav-yosef-b-chiyya» firstOptions secondOptions firstLost secondLost → alternative firstOptions secondOptions secondLost≤preserved firstOptions secondOptions firstLost ∧ (alternative firstOptions secondOptions secondLost=preserved firstOptions secondOptions firstLost ↔ firstLost=secondLost) := by
  unfold preferFirst preserved alternative at *
  grind

theorem alreadyIneligible (firstOptions : Nat) (secondOptions : Nat) (firstLost : Nat) (secondLost : Nat) : firstOptions=0 → firstLost=0 → secondLost=1 → 0<secondOptions → preferFirst «rav-yosef-b-chiyya» firstOptions secondOptions firstLost secondLost ∧ preserved firstOptions secondOptions firstLost=alternative firstOptions secondOptions secondLost+1 := by
  unfold preferFirst preserved alternative at *
  grind

end Talmud.PreservingOptions
