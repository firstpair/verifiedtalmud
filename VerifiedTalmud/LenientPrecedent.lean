import VerifiedTalmud.Catalog

namespace Talmud.LenientPrecedent
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 6:2:2.
MODELING: Compare the proposed restriction to individual disputes with Joshua ben Levi’s broader leniency report. Keep the final challenge about Judah open. -/

def general (p : Person) (lenient : Prop) (follow : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (lenient → follow)

def limited (lenient : Prop) (majorityOpposed : Prop) (follow : Prop) := lenient ∧ ¬majorityOpposed → follow

theorem countercase (lenient : Prop) (majorityOpposed : Prop) (follow : Prop) : limited lenient majorityOpposed follow ∧ ¬general «rabbi-yehoshua-b-levi» lenient follow ↔ lenient ∧ majorityOpposed ∧ ¬follow := by
  unfold general limited at *
  grind

theorem constraintOnObjection (lenient : Prop) (majorityOpposed : Prop) (follow : Prop) : general «rabbi-yehoshua-b-levi» lenient follow → majorityOpposed → ¬follow → ¬lenient := by
  unfold general at *
  grind

end Talmud.LenientPrecedent
