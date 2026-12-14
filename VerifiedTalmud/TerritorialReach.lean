import VerifiedTalmud.Catalog

namespace Talmud.TerritorialReach
open Catalog

/- SOURCE: Berakhot 61b:15.
MODELING: Use the English clarification assigning the wider territorial scope to Akiva. Fix the activity and orientation implicit in the question. -/

def akivaRule (p : Person) (barred : Prop) := p=Person.akiva ∧ barred

def firstRule (abroad : Prop) (barred : Prop) := barred ↔ ¬abroad

theorem discerningTheDisagreement (abroad : Prop) (barred : Prop) : (akivaRule Person.akiva barred ↔ firstRule abroad barred) ↔ ¬abroad := by
  unfold akivaRule firstRule at *
  grind

theorem twoLocations (barred : Prop) : firstRule False barred → ¬firstRule True barred ∧ akivaRule Person.akiva barred := by
  unfold akivaRule firstRule at *
  grind

end Talmud.TerritorialReach
