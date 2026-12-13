import VerifiedTalmud.Catalog

namespace Talmud.BakersCondition
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:8:4.
MODELING: Compare the need-based explanation with the Caesarean report from Jacob bar Aha. Do not infer local practice from the narrower permission. -/

def need (unavailable : Prop) := unavailable

def limited (p : Person) (unavailable : Prop) (baker : Prop) := p=«rabbi-yaakov-b-acha» ∧ unavailable ∧ baker

theorem lostCases (unavailable : Prop) (baker : Prop) : need unavailable ∧ ¬limited «rabbi-yaakov-b-acha» unavailable baker ↔ unavailable ∧ ¬baker := by
  unfold need limited at *
  grind

theorem sourceInsufficiency (unavailable : Prop) (baker : Prop) : baker → (limited «rabbi-yaakov-b-acha» unavailable baker ↔ unavailable) := by
  unfold limited at *
  grind

end Talmud.BakersCondition
