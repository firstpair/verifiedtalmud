import VerifiedTalmud.Catalog

namespace Talmud.FatherStatement
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 2:7:4.
MODELING: Model Ila’s possible disqualifying maternal status as an alternative that can defeat the challenger’s inference. Do not identify the unnamed pair of decisions. -/

def qualified (p : Person) (son : Prop) (priest : Prop) (exceptional : Prop) := p=«rabbi-ila-jerusalem» ∧ (son ∧ ¬exceptional → priest)

def challenge (son : Prop) (priest : Prop) := son → priest

theorem distinguishingCase (son : Prop) (priest : Prop) (exceptional : Prop) : son → ¬priest → (qualified «rabbi-ila-jerusalem» son priest exceptional ↔ exceptional) := by
  unfold qualified at *
  grind

theorem evidenceMissing (son : Prop) (priest : Prop) (exceptional : Prop) : ¬exceptional → (qualified «rabbi-ila-jerusalem» son priest exceptional ↔ challenge son priest) := by
  unfold qualified challenge at *
  grind

end Talmud.FatherStatement
