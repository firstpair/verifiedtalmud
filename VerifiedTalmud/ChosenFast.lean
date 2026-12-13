import VerifiedTalmud.Catalog

namespace Talmud.ChosenFast
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:1:11.
MODELING: Model three cited positive elements of Eleazar's preferred fast. The listed acts are a checklist, not a claim of sufficiency for divine response. -/

def acts (p : Person) (release : Prop) (feed : Prop) (shelter : Prop) := p=«rabbi-elazar-b-pedat» ∧ release ∧ feed ∧ shelter

def outward (fasting : Prop) := fasting

theorem missingObligations (fasting : Prop) (release : Prop) (feed : Prop) (shelter : Prop) : outward fasting → (¬acts «rabbi-elazar-b-pedat» release feed shelter ↔ ¬release ∨ ¬feed ∨ ¬shelter) := by
  unfold acts outward at *
  grind

theorem hospitalityAlone (release : Prop) (feed : Prop) (shelter : Prop) : feed → shelter → (acts «rabbi-elazar-b-pedat» release feed shelter ↔ release) := by
  unfold acts at *
  grind

end Talmud.ChosenFast
