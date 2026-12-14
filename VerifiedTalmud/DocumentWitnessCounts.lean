import VerifiedTalmud.Catalog

namespace Talmud.DocumentWitnessCounts
open Catalog

/- SOURCE: Bava Batra 160b:1–2.
MODELING: Apply the suggested correlation of extra ties with the larger witness requirement. Treat the assigned numbers as minimum counts. -/

def options (plain : Nat) (tied : Nat) := (plain=2 ∧ tied=3) ∨ (plain=3 ∧ tied=2)

def order (plain : Nat) (tied : Nat) := plain<tied

theorem uniqueSelection (plain : Nat) (tied : Nat) : options plain tied → order plain tied → plain=2 ∧ tied=3 := by
  unfold options order at *
  grind

theorem practicalDifference (plain : Nat) (tied : Nat) (count : Nat) : options plain tied → order plain tied → (plain≤count ∧ count<tied ↔ count=2) := by
  unfold options order at *
  grind

end Talmud.DocumentWitnessCounts
