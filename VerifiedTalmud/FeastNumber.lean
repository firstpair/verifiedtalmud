import VerifiedTalmud.Catalog

namespace Talmud.FeastNumber
open Catalog

/- SOURCE: Pesachim 49a:8–9.
MODELING: Apply Rav Hisda's distinction between the first and second betrothal feasts to Rabbi Yehuda and Rabbi Yose. -/

def judah (p : Person) (first : Prop) (required : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (required ↔ first)

def yose (p : Person) (required : Prop) := p=«rabbi-yose-b-chalafta» ∧ required

theorem sharedMeal (first : Prop) (required : Prop) : judah «rabbi-yehudah-b-ilai» first required ∧ yose «rabbi-yose-b-chalafta» required ↔ required ∧ first := by
  unfold judah yose at *
  grind

theorem reconciliationByTiming (first : Prop) : judah «rabbi-yehudah-b-ilai» first True ∧ judah «rabbi-yehudah-b-ilai» False False ↔ first := by
  unfold judah at *
  grind

end Talmud.FeastNumber
