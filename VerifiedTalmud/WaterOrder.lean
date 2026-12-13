import VerifiedTalmud.Catalog

namespace Talmud.WaterOrder
open Catalog

/- SOURCE: Pesachim 34b:5–6.
MODELING: Reish Lakish's transmission distinguishes cleansing contact before dedication from the reverse for the affected festival water. Simultaneous events are excluded. -/

def sequence (p : Person) (contact : Nat) (dedication : Nat) (pure : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((contact<dedication ∧ pure) ∨ (dedication<contact ∧ ¬pure))

theorem temporalEvidence (contact : Nat) (dedication : Nat) (pure : Prop) : sequence «rabbi-shimon-b-lakish» contact dedication pure → (¬pure ↔ dedication<contact) := by
  unfold sequence at *
  grind

theorem reversalTest (contact : Nat) (dedication : Nat) (pure : Prop) : sequence «rabbi-shimon-b-lakish» contact dedication pure → (sequence «rabbi-shimon-b-lakish» dedication contact (¬pure) ∧ ¬sequence «rabbi-shimon-b-lakish» dedication contact pure) := by
  unfold sequence at *
  grind

end Talmud.WaterOrder
