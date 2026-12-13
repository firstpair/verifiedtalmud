import VerifiedTalmud.Catalog

namespace Talmud.HouseholdLoavesReading
open Catalog

/- SOURCE: Zevachim 72b:2.
MODELING: Compare the six listed items, Akiva's addition of household loaves, and Meir's counting criterion. Do not assume any counting custom for a new item. -/

def seven (p : Person) (listed : Prop) (loaf : Prop) := p=Person.akiva ∧ (listed ∨ loaf)

def meir (p : Person) (counted : Prop) := p=«rabbi-meir» ∧ counted

theorem independentCustom (listed : Prop) (loaf : Prop) (counted : Prop) : meir «rabbi-meir» counted ∧ ¬seven Person.akiva listed loaf ↔ counted ∧ ¬listed ∧ ¬loaf := by
  unfold seven meir at *
  grind

theorem testingTheAddition (listed : Prop) (loaf : Prop) (counted : Prop) : ¬listed → ((meir «rabbi-meir» counted ↔ seven Person.akiva listed loaf) ↔ (counted ↔ loaf)) := by
  unfold seven meir at *
  grind

end Talmud.HouseholdLoavesReading
