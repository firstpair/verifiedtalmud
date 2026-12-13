import VerifiedTalmud.Catalog

namespace Talmud.ExportedBreadTest
open Catalog

/- SOURCE: Jerusalem Talmud Challah 2:1:6.
MODELING: Restrict attention to bread from local grain and test the two readings against place of preparation. Do not extend the rule to imports. -/

def origin (p : Person) (grown : Prop) := p=Person.eliezer ∧ grown

def place (p : Person) (grown : Prop) (here : Prop) := p=Person.akiva ∧ grown ∧ here

theorem disagreementLocus (grown : Prop) (here : Prop) : origin Person.eliezer grown ∧ ¬place Person.akiva grown here ↔ grown ∧ ¬here := by
  unfold origin place at *
  grind

theorem returnComparison (grown : Prop) : origin Person.eliezer grown → place Person.akiva grown True ∧ ¬place Person.akiva grown False := by
  unfold origin place at *
  grind

end Talmud.ExportedBreadTest
