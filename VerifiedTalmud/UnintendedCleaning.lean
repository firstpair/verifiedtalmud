import VerifiedTalmud.Catalog

namespace Talmud.UnintendedCleaning
open Catalog

/- SOURCE: Shabbat 50a:15–18.
MODELING: For the proposed natron and sand resolution hold preparation irrelevant and restrict to the unintended-result dispute. No decision on the next objection. -/

def judah (p : Person) (unintended : Prop) (barred : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (unintended → barred)

def shimon (p : Person) (unintended : Prop) (barred : Prop) := p=«shimon-bar-yochai» ∧ (unintended → ¬barred)

theorem noPreparationInference (unintended : Prop) (barred : Prop) : unintended → (judah «rabbi-yehudah-b-ilai» unintended barred ↔ ¬shimon «shimon-bar-yochai» unintended barred) := by
  unfold judah shimon at *
  grind

theorem limitOfReconstruction (unintended : Prop) (prepared : Prop) (barred : Prop) : prepared → judah «rabbi-yehudah-b-ilai» unintended barred → shimon «shimon-bar-yochai» unintended barred → ¬unintended := by
  unfold judah shimon at *
  grind

end Talmud.UnintendedCleaning
