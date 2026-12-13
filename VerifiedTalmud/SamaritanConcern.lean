import VerifiedTalmud.Catalog

namespace Talmud.SamaritanConcern
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 6:1:16.
MODELING: Abbahu’s permission and Yehuda ben Pazi’s alternative explanation of actual concern. Compare the proposed expectation of no concern with a model in which incomplete control also suffices. -/

def alternative (p : Person) (allowed : Prop) (control : Prop) (concern : Prop) := p=«rabbi-yehudah-b-pazi» ∧ (concern ↔ ¬allowed ∨ ¬control)

theorem caseReconciled (allowed : Prop) (control : Prop) (concern : Prop) : alternative «rabbi-yehudah-b-pazi» allowed control concern → allowed → (concern ↔ ¬control) := by
  unfold alternative at *
  grind

theorem inferenceRestored (allowed : Prop) (control : Prop) (concern : Prop) : alternative «rabbi-yehudah-b-pazi» allowed control concern → control → concern → ¬allowed := by
  unfold alternative at *
  grind

end Talmud.SamaritanConcern
