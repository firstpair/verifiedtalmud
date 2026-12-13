import VerifiedTalmud.Catalog

namespace Talmud.SuspendedQuilts
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 8:8:5.
MODELING: Yohanan confines the dispensation to sukkah. The counter-report challenges that only if the Sabbath permission exemplifies the same rule. -/

def restriction (p : Person) (limited : Prop) := p=«rabbi-yochanan-b-napacha» ∧ limited

def report (limited : Prop) (permitted : Prop) (applies : Prop) := permitted ∧ (applies → ¬limited)

theorem applicationGap (limited : Prop) (permitted : Prop) (applies : Prop) : restriction «rabbi-yochanan-b-napacha» limited → report limited permitted applies → ¬applies := by
  unfold restriction report at *
  grind

theorem conditionalRefutation (limited : Prop) (permitted : Prop) (applies : Prop) : restriction «rabbi-yochanan-b-napacha» limited → permitted → (¬report limited permitted applies ↔ applies) := by
  unfold restriction report at *
  grind

end Talmud.SuspendedQuilts
