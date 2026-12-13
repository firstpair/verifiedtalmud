import VerifiedTalmud.Catalog

namespace Talmud.HouseholdTasks
open Catalog

/- SOURCE: Ketubot 4b:3.
MODELING: Huna lists pouring, preparing the bed and washing as exceptions. Test tasks by membership, not contemporary practice. -/

def householdTasks (p : Person) (cup : Prop) (bed : Prop) (wash : Prop) := p=«rav-huna» ∧ (¬(cup ∨ bed ∨ wash))

theorem criterion (bed : Prop) (wash : Prop) : householdTasks «rav-huna» False bed wash ∧ ¬householdTasks «rav-huna» True bed wash ↔ ¬bed ∧ ¬wash := by
  unfold householdTasks at *
  grind

theorem consequence (cup : Prop) (bed : Prop) (wash : Prop) : householdTasks «rav-huna» cup bed wash ↔ householdTasks «rav-huna» wash cup bed := by
  unfold householdTasks at *
  grind

end Talmud.HouseholdTasks
