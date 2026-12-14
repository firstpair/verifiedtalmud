import VerifiedTalmud.Catalog

namespace Talmud.ProhibitedFoodOath
open Catalog

/- SOURCE: Shevuot 22b:15.
MODELING: Restrict to the expressly prohibited foods listed in the second case. Compare Shimon's exemption with the separate rule about the conditional benefit vow without attributing the latter to him. -/

def exemption (p : Person) (listed : Prop) (liable : Prop) := p=«shimon-bar-yochai» ∧ (listed → ¬liable)

def conditionRule (listed : Prop) (benefitBar : Prop) := listed → benefitBar

theorem differentEffects (listed : Prop) (liable : Prop) (benefitBar : Prop) : listed → (exemption «shimon-bar-yochai» listed liable ∧ conditionRule listed benefitBar ↔ ¬liable ∧ benefitBar) := by
  unfold exemption conditionRule at *
  grind

theorem noEquivalence (listed : Prop) (liable : Prop) (benefitBar : Prop) : exemption «shimon-bar-yochai» listed liable → conditionRule listed benefitBar → (liable ↔ benefitBar) → ¬listed := by
  unfold exemption conditionRule at *
  grind

end Talmud.ProhibitedFoodOath
