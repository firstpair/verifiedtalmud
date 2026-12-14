import VerifiedTalmud.Catalog

namespace Talmud.EligibilityAtFalling
open Catalog

/- SOURCE: Yevamot 30a:8–9.
MODELING: Model Rav’s rule on cases ineligible at the current falling. Compare the rejected limitation to those also ineligible at the first falling. -/

def ravRule (p : Person) (now : Prop) (barred : Prop) := p=rav ∧ (¬now → barred)

def limited (earlier : Prop) (now : Prop) (barred : Prop) := ¬now ∧ ¬earlier → barred

theorem novelApplication (earlier : Prop) (now : Prop) (barred : Prop) : limited earlier now barred ∧ ¬ravRule rav now barred ↔ earlier ∧ ¬now ∧ ¬barred := by
  unfold ravRule limited at *
  grind

theorem independentHistory (earlier : Prop) (now : Prop) (barred : Prop) : ¬earlier → (ravRule rav now barred ↔ limited earlier now barred) := by
  unfold ravRule limited at *
  grind

end Talmud.EligibilityAtFalling
