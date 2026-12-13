import VerifiedTalmud.Catalog

namespace Talmud.SauceReversal
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:6:2.
MODELING: Model the opening fish sauce contrast. Keep the permissibility of adding wine separate from permission to laypeople afterwards. -/

def rabbiCase (p : Person) (adding : Prop) (layUse : Prop) := p=rabi ∧ adding ∧ ¬layUse

def opponent (p : Person) (adding : Prop) (layUse : Prop) := p=«rabbi-elazar-b-shimon» ∧ ¬adding ∧ layUse

theorem reversedInference (adding : Prop) (layUse : Prop) : rabbiCase rabi adding layUse ∨ opponent «rabbi-elazar-b-shimon» adding layUse → (adding ↔ ¬layUse) := by
  unfold rabbiCase opponent at *
  grind

theorem positionRecovery (adding : Prop) (layUse : Prop) : rabbiCase rabi adding layUse ∨ opponent «rabbi-elazar-b-shimon» adding layUse → (layUse ↔ opponent «rabbi-elazar-b-shimon» adding layUse ∧ ¬rabbiCase rabi adding layUse) := by
  unfold rabbiCase opponent at *
  grind

end Talmud.SauceReversal
