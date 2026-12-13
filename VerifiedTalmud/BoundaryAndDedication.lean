import VerifiedTalmud.Catalog

namespace Talmud.BoundaryAndDedication
open Catalog

/- SOURCE: Jerusalem Talmud Peah 2:1:4–5.
MODELING: The rule of Yose son of Hanina excludes cross-field dedication. A distinct boundary entails a failed designation only if the particular gift counts as coming from another field. -/

def rule (p : Person) (foreign : Prop) (holy : Prop) := p=«rabbi-yose-b-chanina» ∧ (foreign → ¬holy)

def extension (distinct : Prop) (foreign : Prop) := distinct → foreign

theorem applyingTheBoundaryExtension (distinct : Prop) (foreign : Prop) (holy : Prop) : rule «rabbi-yose-b-chanina» foreign holy → extension distinct foreign → distinct → ¬holy := by
  unfold rule extension at *
  grind

theorem whyAnotherPremiseMatters (distinct : Prop) (foreign : Prop) : distinct → ((rule «rabbi-yose-b-chanina» foreign True ∧ rule «rabbi-yose-b-chanina» foreign False) ↔ ¬extension distinct foreign) := by
  unfold rule extension at *
  grind

end Talmud.BoundaryAndDedication
