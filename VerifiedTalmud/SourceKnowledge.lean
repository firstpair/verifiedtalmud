import VerifiedTalmud.Catalog

namespace Talmud.SourceKnowledge
open Catalog

/- SOURCE: Shevuot 18b:12–13.
MODELING: According to Hizkiyya compare the initial awareness requirement alone with all later conditions fixed. -/

def detailed (p : Person) (aware : Prop) (identified : Prop) := p=Person.eliezer ∧ aware ∧ identified

def general (p : Person) (aware : Prop) := p=Person.akiva ∧ aware

theorem practicalDifference (aware : Prop) (identified : Prop) : general Person.akiva aware ∧ ¬detailed Person.eliezer aware identified ↔ aware ∧ ¬identified := by
  unfold detailed general at *
  grind

theorem commonFailure (aware : Prop) (identified : Prop) : ¬general Person.akiva aware ∧ ¬detailed Person.eliezer aware identified ↔ ¬aware := by
  unfold detailed general at *
  grind

end Talmud.SourceKnowledge
