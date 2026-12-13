import VerifiedTalmud.Catalog

namespace Talmud.AdarObservation
open Catalog

/- SOURCE: Sanhedrin 18b:11–13.
MODELING: The objection to Rav Pappa cites the herders. Its force would depend on reliance upon their observations rather than independent calculation. Compare permitting corroboration with requiring it. -/

def supports (target : Person) (calculation signs required : Prop) := target=«rav-pappa» ∧ calculation ∧ (required → signs)

theorem gap (c s : Prop) : supports «rav-pappa» c s False ∧ ¬supports «rav-pappa» c s True ↔ c ∧ ¬s := by
  unfold supports at *
  grind

theorem alone (r : Prop) : ¬supports «rav-pappa» False True r := by
  unfold supports at *
  grind

end Talmud.AdarObservation
