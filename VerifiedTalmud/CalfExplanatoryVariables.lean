import VerifiedTalmud.Catalog

namespace Talmud.CalfExplanatoryVariables
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 3:4:7.
MODELING: Compare only the court category in the two explanations, the last report shared by Rav and Levi bar Sisi. Ritual means one of the three listed cultic acts. -/

def evidence (p : Person) (witnesses : Prop) (warned : Prop) := p=Person.eliezer ∧ witnesses ∧ warned

def conduct (p : Person) (ritual : Prop) := p=rav ∧ ritual

theorem oppositePredictions (witnesses : Prop) (warned : Prop) (ritual : Prop) : evidence Person.eliezer witnesses warned ∧ ¬conduct rav ritual ↔ witnesses ∧ warned ∧ ¬ritual := by
  unfold evidence conduct at *
  grind

theorem compatibilityPremise (witnesses : Prop) (warned : Prop) (ritual : Prop) : (evidence Person.eliezer witnesses warned ↔ conduct rav ritual) → (¬witnesses ∨ ¬warned) → ¬ritual := by
  unfold evidence conduct at *
  grind

end Talmud.CalfExplanatoryVariables
