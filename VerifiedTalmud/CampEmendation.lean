import VerifiedTalmud.Catalog

namespace Talmud.CampEmendation
open Catalog

/- SOURCE: Pesachim 68a:6–7.
MODELING: Initial and corrected assignment of the two clauses in the exchange before Yitzhak bar Avdimi. Model separate compliance at each camp, not the sequence objection itself. -/

def original (inner : Prop) (outer : Prop) := ¬inner ∧ ¬outer

def revised (inner : Prop) (outer : Prop) := ¬outer ∧ ¬inner

theorem sameCombinedScope (inner : Prop) (outer : Prop) : original inner outer ↔ revised inner outer := by
  unfold original revised at *
  grind

theorem firstClauseDiagnostic (inner : Prop) (outer : Prop) : (inner ↔ ¬outer) → ¬original inner outer ∧ ¬revised inner outer ∧ ¬(¬inner ↔ ¬outer) := by
  unfold original revised at *
  grind

end Talmud.CampEmendation
