import VerifiedTalmud.Catalog

namespace Talmud.EligibilityAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 3:7:3.
MODELING: Model the last exchange responding to Hiyya bar Abba, separating cases that mention priesthood from the cited counterexample. Avoid adjudicating competing textual readings earlier in the paragraph. -/

def blanket (lay : Prop) (woman : Prop) := lay → woman

def qualified (lay : Prop) (woman : Prop) (priestText : Prop) := priestText ∧ lay → woman

theorem exceptionIsolated (lay : Prop) (woman : Prop) (priestText : Prop) : qualified lay woman priestText ∧ ¬blanket lay woman ↔ ¬priestText ∧ lay ∧ ¬woman := by
  unfold blanket qualified at *
  grind

theorem application (lay : Prop) (woman : Prop) (priestText : Prop) : qualified lay woman priestText → priestText → ¬woman → ¬lay := by
  unfold qualified at *
  grind

end Talmud.EligibilityAnalogy
