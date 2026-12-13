import VerifiedTalmud.Catalog

namespace Talmud.AscendingResidences
open Catalog

/- SOURCE: Ketubot 110b:7–12.
MODELING: For moves among abroad, elsewhere in the Land and Jerusalem use respective ranks zero, one and two. Model only the upward claim, regardless of the stated difference in amenities. -/

def land (current : Nat) (destination : Nat) := current=0 ∧ 1≤destination ∧ destination≤2

def city (current : Nat) (destination : Nat) := current=1 ∧ destination=2

theorem allAscents (current : Nat) (destination : Nat) : destination≤2 → (land current destination ∨ city current destination ↔ current<destination) := by
  unfold land city at *
  grind

theorem twostepRoute (current : Nat) (destination : Nat) : ∀ middle, (land current middle ∨ city current middle) → (land middle destination ∨ city middle destination) → middle=1 ∧ land current destination := by
  unfold land city at *
  grind

end Talmud.AscendingResidences
