import VerifiedTalmud.Catalog

namespace Talmud.ExileCommandments
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:8:2.
MODELING: Compare the provisional geographic restriction with the correction based on tefillin and study. Treat the passage's land-dependent class in the stated generalization only. -/

def provisional (inLand : Prop) (applies : Prop) := applies ↔ inLand

def corrected (inLand : Prop) (dependent : Prop) (applies : Prop) := applies ↔ inLand ∨ ¬dependent

theorem changeInScope (inLand : Prop) (dependent : Prop) (applies : Prop) : corrected inLand dependent applies ∧ ¬provisional inLand applies ↔ ¬inLand ∧ ¬dependent ∧ applies := by
  unfold provisional corrected at *
  grind

theorem diagnosticNonapplication (inLand : Prop) (dependent : Prop) (applies : Prop) : corrected inLand dependent applies → (¬applies ↔ dependent ∧ ¬inLand) ∧ (inLand → corrected inLand True applies ∧ corrected inLand False applies) := by
  unfold corrected at *
  grind

end Talmud.ExileCommandments
