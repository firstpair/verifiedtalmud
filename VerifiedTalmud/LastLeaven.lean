import VerifiedTalmud.Catalog

namespace Talmud.LastLeaven
open Catalog

/- SOURCE: Avodah Zarah 49a:5–8.
MODELING: Hold the two independently insufficient starters fixed. Compare Abaye’s proposed restriction with the alternative literal last-element reading of Eliezer without adjudicating between them. -/

def strict (r p : Person) (last removed : Prop) := r=abaye ∧ p=Person.eliezer ∧ (last ∨ ¬removed)
def literal (p : Person) (last : Prop) := p=Person.eliezer ∧ last

theorem gap (l r : Prop) : strict abaye Person.eliezer l r ∧ ¬literal Person.eliezer l ↔ ¬l ∧ ¬r := by
  unfold strict literal at *
  grind

theorem reverse (l : Prop) : strict abaye Person.eliezer l False ∧ strict abaye Person.eliezer (¬l) False ∧ ¬(literal Person.eliezer l ↔ literal Person.eliezer (¬l)) := by
  unfold strict literal at *
  grind

end Talmud.LastLeaven
