import VerifiedTalmud.Catalog

namespace Talmud.SackImpressions
open Catalog

/- SOURCE: Shabbat 80b:6.
MODELING: Compare the two seals in one unit of earth. The smaller letter mark is an explicit ordering assumption. -/

def akivaRule (p : Person) (sack : Nat) (earth : Nat) := p=Person.akiva ∧ sack≤earth

def others (letter : Nat) (earth : Nat) := letter≤earth

theorem interval (sack : Nat) (letter : Nat) (earth : Nat) : others letter earth ∧ ¬akivaRule Person.akiva sack earth ↔ letter≤earth ∧ earth<sack := by
  unfold akivaRule others at *
  grind

theorem deficit (sack : Nat) (letter : Nat) (earth : Nat) (addend : Nat) : others letter earth → ¬akivaRule Person.akiva sack earth → (akivaRule Person.akiva sack (earth+addend) ↔ sack-earth≤addend) := by
  unfold akivaRule others at *
  grind

end Talmud.SackImpressions
