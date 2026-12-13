import VerifiedTalmud.Catalog

namespace Talmud.TwoLoafIdentification
open Catalog

/- SOURCE: Eruvin 36a:11–13.
MODELING: Assume precisely one pure loaf and reliable identification of a pure loaf. Huna's common daytime meal requirement demands usable identification, not merely existence. -/

def sound (leftPure : Prop) (knowLeft : Prop) (knowRight : Prop) := (knowLeft → leftPure) ∧ (knowRight → ¬leftPure)

def usable (p : Person) (leftPure : Prop) (knowLeft : Prop) (knowRight : Prop) := p=«rav-huna» ∧ ((leftPure ∧ knowLeft) ∨ (¬leftPure ∧ knowRight))

theorem whyAssuranceFails (leftPure : Prop) (knowLeft : Prop) (knowRight : Prop) : sound leftPure knowLeft knowRight → (¬usable «rav-huna» leftPure knowLeft knowRight ↔ ¬knowLeft ∧ ¬knowRight) := by
  unfold sound usable at *
  grind

theorem uniqueUsableLoaf (leftPure : Prop) (knowLeft : Prop) (knowRight : Prop) : sound leftPure knowLeft knowRight → usable «rav-huna» leftPure knowLeft knowRight → (knowLeft ↔ ¬knowRight) := by
  unfold sound usable at *
  grind

end Talmud.TwoLoafIdentification
