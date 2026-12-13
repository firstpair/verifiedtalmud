import VerifiedTalmud.Catalog

namespace Talmud.NicanorEve
open Catalog

/- SOURCE: Taanit 18b:5–6.
MODELING: Compare restoration of a fasting prohibition on the twelfth as the eve of Nicanor with Rav Ashi's refusal to restore it after abolition. Hold other grounds absent. -/

def ordinary (eve : Prop) (barred : Prop) := eve → barred

def reply (p : Person) (abolished : Prop) (barred : Prop) := p=«rav-ashi» ∧ (abolished → ¬barred)

theorem competingStatuses (abolished : Prop) (eve : Prop) (barred : Prop) : abolished → eve → (reply «rav-ashi» abolished barred ↔ ¬ordinary eve barred) := by
  unfold ordinary reply at *
  grind

theorem scopeOfAbolition (abolished : Prop) (eve : Prop) (barred : Prop) : reply «rav-ashi» abolished barred → abolished → eve → ¬barred ∧ ¬ordinary eve barred := by
  unfold ordinary reply at *
  grind

end Talmud.NicanorEve
