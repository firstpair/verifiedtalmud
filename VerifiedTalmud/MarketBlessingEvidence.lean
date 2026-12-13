import VerifiedTalmud.Catalog

namespace Talmud.MarketBlessingEvidence
open Catalog

/- SOURCE: Eruvin 40b:12–13.
MODELING: Compare Nahman's unrestricted location proposal with the counterproposal of a coincidentally available cup. Restrict to otherwise eligible occasions and a report that the blessing was said. -/

def location (p : Person) (occasion : Prop) (blessing : Prop) := p=«rav-nachman-b-yaakov» ∧ (blessing → occasion)

def cupRule (occasion : Prop) (cup : Prop) (blessing : Prop) := blessing → occasion ∧ cup

theorem criticalObservation (occasion : Prop) (cup : Prop) (blessing : Prop) : location «rav-nachman-b-yaakov» occasion blessing ∧ ¬cupRule occasion cup blessing ↔ blessing ∧ occasion ∧ ¬cup := by
  unfold location cupRule at *
  grind

theorem cupPresent (occasion : Prop) (cup : Prop) (blessing : Prop) : cup → (location «rav-nachman-b-yaakov» occasion blessing ↔ cupRule occasion cup blessing) := by
  unfold location cupRule at *
  grind

end Talmud.MarketBlessingEvidence
