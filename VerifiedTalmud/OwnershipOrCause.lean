import VerifiedTalmud.Catalog

namespace Talmud.OwnershipOrCause
open Catalog

/- SOURCE: Bava Kamma 50a:1–2.
MODELING: Compare only the two textual grounds for assigning responsibility, not complete liability rules. -/

def owner (p : Person) (retained : Prop) := p=Person.akiva ∧ retained

def cause (p : Person) (caused : Prop) := p=«rabbi-yishmael-b-elisha» ∧ caused

theorem scopeSplit (retained : Prop) (caused : Prop) : ¬(owner Person.akiva retained ↔ cause «rabbi-yishmael-b-elisha» caused) ↔ (retained ∧ ¬caused) ∨ (caused ∧ ¬retained) := by
  unfold owner cause at *
  grind

theorem generalCoverage (retained : Prop) (caused : Prop) : (retained → caused) → (¬(owner Person.akiva retained ↔ cause «rabbi-yishmael-b-elisha» caused) ↔ caused ∧ ¬retained) := by
  unfold owner cause at *
  grind

end Talmud.OwnershipOrCause
