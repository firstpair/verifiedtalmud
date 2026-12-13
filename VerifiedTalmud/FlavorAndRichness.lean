import VerifiedTalmud.Catalog

namespace Talmud.FlavorAndRichness
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 9:14:1.
MODELING: Compare Joshua’s reported loss of taste with Yose’s additional loss of richness using separate predicates. A report silent on richness leaves that issue open. -/

def earlier (p : Person) (tasteLost : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ tasteLost

def addition (p : Person) (tasteLost : Prop) (richnessLost : Prop) := p=«rabbi-yose-b-chalafta» ∧ tasteLost ∧ richnessLost

theorem independentLoss (tasteLost : Prop) (richnessLost : Prop) : earlier «rabbi-yehoshua-b-hananyah» tasteLost ∧ ¬addition «rabbi-yose-b-chalafta» tasteLost richnessLost ↔ tasteLost ∧ ¬richnessLost := by
  unfold earlier addition at *
  grind

theorem whenEquivalent (tasteLost : Prop) (richnessLost : Prop) : (earlier «rabbi-yehoshua-b-hananyah» tasteLost ↔ addition «rabbi-yose-b-chalafta» tasteLost richnessLost) ↔ richnessLost ∨ ¬tasteLost := by
  unfold earlier addition at *
  grind

end Talmud.FlavorAndRichness
