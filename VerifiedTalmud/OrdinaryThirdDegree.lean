import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryThirdDegree
open Catalog

/- SOURCE: Chullin 33b:10–12.
MODELING: Test limiting primary hands to sacred contexts against Akiva's transmission from second to third for ordinary food. -/

def rule (p : Person) (second : Prop) (third : Prop) := p=Person.akiva ∧ (second → third)

def requiresFirst (primary : Prop) (third : Prop) := third → primary

theorem alternativeRoute (primary : Prop) (second : Prop) (third : Prop) : rule Person.akiva second third → second → ¬primary → ¬requiresFirst primary third := by
  unfold rule requiresFirst at *
  grind

theorem diagnosticFailure (primary : Prop) (second : Prop) (third : Prop) : rule Person.akiva second third → requiresFirst primary third → second → primary ∧ third := by
  unfold rule requiresFirst at *
  grind

end Talmud.OrdinaryThirdDegree
