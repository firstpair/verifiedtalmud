import VerifiedTalmud.Catalog

namespace Talmud.NursingDirection
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:1:1.
MODELING: Compare the two directional permissions in this Mishnah. Inward means the permitted direction of service. Home denotes the stated condition for nursing. -/

def delivery (inward : Prop) := inward

def nursing (inward : Prop) (home : Prop) := inward ∧ home

theorem differentConditions (inward : Prop) (home : Prop) : delivery inward ∧ ¬nursing inward home ↔ inward ∧ ¬home := by
  unfold delivery nursing at *
  grind

theorem noReversal (inward : Prop) (home : Prop) : delivery inward ∨ nursing inward home → ¬delivery (¬inward) ∧ ¬nursing (¬inward) home := by
  unfold delivery nursing at *
  grind

end Talmud.NursingDirection
