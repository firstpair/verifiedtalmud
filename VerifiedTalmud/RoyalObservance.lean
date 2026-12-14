import VerifiedTalmud.Catalog

namespace Talmud.RoyalObservance
open Catalog

/- SOURCE: Avodah Zarah 11a:8–10.
MODELING: Do not confuse the memorial custom with worship. Compare predictions of accompanying worship for the king's death. -/

def constant (p : Person) (worship : Prop) := p=«rabbi-meir» ∧ worship

def conditional (publicRite : Prop) (worship : Prop) := worship ↔ publicRite

theorem disagreement (publicRite : Prop) (worship : Prop) : ¬(constant «rabbi-meir» worship ↔ conditional publicRite worship) ↔ ¬publicRite := by
  unfold constant conditional at *
  grind

theorem confirmedAbsence (publicRite : Prop) (worship : Prop) : ¬worship → constant «rabbi-meir» worship ∨ conditional publicRite worship → ¬constant «rabbi-meir» worship ∧ ¬publicRite := by
  unfold constant conditional at *
  grind

end Talmud.RoyalObservance
