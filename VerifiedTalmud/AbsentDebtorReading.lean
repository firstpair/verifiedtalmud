import VerifiedTalmud.Catalog

namespace Talmud.AbsentDebtorReading
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 8:6:10.
MODELING: Jeremiah explains collection in absence by accruing interest. The reply introduces the foreign guarantee. Combine these with the necessary oath as explanatory tests alone. -/

def urgency (p : Person) (accrual : Prop) := p=«rabbi-yirmeyah» ∧ accrual

def joint (accrual : Prop) (guarantee : Prop) (oath : Prop) := accrual ∧ guarantee ∧ oath

theorem additionalObstacles (accrual : Prop) (guarantee : Prop) (oath : Prop) : urgency «rabbi-yirmeyah» accrual → (¬joint accrual guarantee oath ↔ ¬guarantee ∨ ¬oath) := by
  unfold urgency joint at *
  grind

theorem urgencyAloneInsufficient (accrual : Prop) (guarantee : Prop) (oath : Prop) : guarantee → (joint accrual guarantee oath ↔ urgency «rabbi-yirmeyah» accrual ∧ oath) := by
  unfold urgency joint at *
  grind

end Talmud.AbsentDebtorReading
