import VerifiedTalmud.Catalog

namespace Talmud.AdditionalExamples
open Catalog

/- SOURCE: Beitzah 25b:8.
MODELING: Lakish’s three examples form the base. Test each supplement independently without assuming a combined tradition. -/

def listSize (p : Person) (total : Nat) (goat : Nat) (caper : Nat) := p=«rabbi-shimon-b-lakish» ∧ goat≤1 ∧ caper≤1 ∧ total=3+goat+caper

theorem ambiguousFour (total : Nat) (goat : Nat) (caper : Nat) : listSize «rabbi-shimon-b-lakish» total goat caper → (total=4 ↔ goat≠caper) := by
  unfold listSize at *
  grind

theorem combinedReading (total : Nat) (goat : Nat) (caper : Nat) : listSize «rabbi-shimon-b-lakish» total goat caper → (total=5 ↔ goat=1 ∧ caper=1) := by
  unfold listSize at *
  grind

end Talmud.AdditionalExamples
