import VerifiedTalmud.Catalog

namespace Talmud.DoorsOrOccupants
open Catalog

/- SOURCE: Bava Batra 11b:5–6.
MODELING: Interpret Ami's billeting answer as one equal unit per person and the baraita's yard division as one per doorway. Compare relative rankings within each distribution, without fixing actual rates. -/

def heavier (p : Person) (people : Nat) (otherPeople : Nat) := p=«rabbi-ammi» ∧ otherPeople<people

def greater (doors : Nat) (otherDoors : Nat) := otherDoors<doors

theorem divergentRankings (people : Nat) (doors : Nat) (otherPeople : Nat) (otherDoors : Nat) : heavier «rabbi-ammi» people otherPeople ∧ ¬greater doors otherDoors ↔ otherPeople<people ∧ doors≤otherDoors := by
  unfold heavier greater at *
  grind

theorem thirdHousehold (people : Nat) (otherPeople : Nat) (otherDoors : Nat) : heavier «rabbi-ammi» people otherPeople → ∀ n d, otherPeople<n → n<people → d≤otherDoors → heavier «rabbi-ammi» n otherPeople ∧ ¬greater d otherDoors := by
  unfold heavier greater at *
  grind

end Talmud.DoorsOrOccupants
