import VerifiedTalmud.Catalog

namespace Talmud.DisclosureDilemma
open Catalog

/- SOURCE: Shabbat 97a:2.
MODELING: Read the objection to Akiva as a dilemma about disclosing a hidden claim concerning Aaron. Accuracy is left unresolved. -/

def breach (p : Person) (disclosed : Prop) (accurate : Prop) (concealed : Prop) := p=Person.akiva ∧ disclosed ∧ accurate ∧ concealed

def slander (disclosed : Prop) (accurate : Prop) := disclosed ∧ ¬accurate

theorem exhaustion (disclosed : Prop) (accurate : Prop) (concealed : Prop) : concealed → ((breach Person.akiva disclosed accurate concealed ∨ slander disclosed accurate) ↔ disclosed) ∧ ¬(breach Person.akiva disclosed accurate concealed ∧ slander disclosed accurate) := by
  unfold breach slander at *
  grind

theorem onlyEscape (disclosed : Prop) (accurate : Prop) (concealed : Prop) : disclosed → (¬breach Person.akiva disclosed accurate concealed ∧ ¬slander disclosed accurate ↔ accurate ∧ ¬concealed) := by
  unfold breach slander at *
  grind

end Talmud.DisclosureDilemma
