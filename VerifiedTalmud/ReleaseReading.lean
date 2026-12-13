import VerifiedTalmud.Catalog

namespace Talmud.ReleaseReading
open Catalog

/- SOURCE: Chullin 141b:6–8.
MODELING: Separate continued duty to release from whether that release alone suffices for discharge. The proposed reading of Rabbi Yehuda takes no subsequent duty literally. The anonymous objection construes the negative as denying discharge by release alone. No selection between readings. -/

def literal (p : Person) (remains : Prop) (aloneSuffices : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬remains ∧ ¬aloneSuffices

def weaker (aloneSuffices : Prop) := ¬aloneSuffices

theorem lostPrecision (remains : Prop) (aloneSuffices : Prop) : weaker aloneSuffices ∧ ¬literal «rabbi-yehudah-b-ilai» remains aloneSuffices ↔ remains ∧ ¬aloneSuffices := by
  unfold literal weaker at *
  grind

theorem extraPremise (remains : Prop) (aloneSuffices : Prop) : weaker aloneSuffices → (literal «rabbi-yehudah-b-ilai» remains aloneSuffices ↔ (remains → aloneSuffices)) := by
  unfold literal weaker at *
  grind

end Talmud.ReleaseReading
