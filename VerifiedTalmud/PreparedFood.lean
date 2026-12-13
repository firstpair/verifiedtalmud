import VerifiedTalmud.Catalog

namespace Talmud.PreparedFood
open Catalog

/- SOURCE: Chullin 35b:1–3.
MODELING: Yitzhak’s reply treats credibility for consecrated contents as extending to connected teruma. Test the effect on an otherwise independent trust decision. -/

def preparedFood (p : Person) (ordinary : Prop) (connected : Prop) (trusted : Prop) := p=«rabbi-yitzhak» ∧ (ordinary ∨ (connected ∧ trusted))

theorem criterion (ordinary : Prop) (connected : Prop) (trusted : Prop) : preparedFood «rabbi-yitzhak» ordinary connected trusted ∧ ¬ordinary ↔ connected ∧ trusted ∧ ¬ordinary := by
  unfold preparedFood at *
  grind

theorem consequence (ordinary : Prop) (connected : Prop) (trusted : Prop) : preparedFood «rabbi-yitzhak» ordinary connected trusted ∧ ¬preparedFood «rabbi-yitzhak» ordinary False trusted ↔ ¬ordinary ∧ connected ∧ trusted := by
  unfold preparedFood at *
  grind

end Talmud.PreparedFood
