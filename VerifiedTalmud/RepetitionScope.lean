import VerifiedTalmud.Catalog

namespace Talmud.RepetitionScope
open Catalog

/- SOURCE: Menachot 19a:18–19.
MODELING: Rav’s repetition test for meal offerings is challenged by statute terminology. The answer restricts the latter to eating. Compare the two possible scopes. -/

def repetitionScope (p : Person) (repeated : Prop) (eating : Prop) (broad : Prop) := p=rav ∧ (repeated ∨ eating ∨ broad)

theorem criterion (repeated : Prop) (eating : Prop) : repetitionScope rav repeated eating True ∧ ¬repetitionScope rav repeated eating False ↔ ¬repeated ∧ ¬eating := by
  unfold repetitionScope at *
  grind

theorem consequence (repeated : Prop) : repetitionScope rav repeated False False ↔ repeated := by
  unfold repetitionScope at *
  grind

end Talmud.RepetitionScope
