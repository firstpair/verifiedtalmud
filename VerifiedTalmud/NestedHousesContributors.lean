import VerifiedTalmud.Catalog

namespace Talmud.NestedHousesContributors
open Catalog

/- SOURCE: Eruvin 75b:13–14.
MODELING: Number the ten homes from the inside starting with one. Johanan's additional outer home is the one immediately outside the innermost. -/

def inner (p : Person) (position : Nat) := p=«shmuel-(amora)» ∧ position=1

def adjacent (p : Person) (position : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (position=1 ∨ position=2)

theorem addedHome (position : Nat) : adjacent «rabbi-yochanan-b-napacha» position ∧ ¬inner «shmuel-(amora)» position ↔ position=2 := by
  unfold inner adjacent at *
  grind

theorem suffixAgreement (position : Nat) : 1≤position → position≤10 → ((∀ i, position≤i → i≤10 → (inner «shmuel-(amora)» i ↔ adjacent «rabbi-yochanan-b-napacha» i)) ↔ 2<position) := by
  unfold inner adjacent
  intro hlo hhi
  constructor
  · intro h; specialize h 2; grind
  · grind

end Talmud.NestedHousesContributors
