import VerifiedTalmud.Catalog

namespace Talmud.MortgageProducePractice
open Catalog

/- SOURCE: Bava Metzia 67b:12.
MODELING: Compare consumption with a deduction by observed practice. Keep the generation of Ravina and the identification of Kahana open. Abstention is not a ruling of prohibition. -/

def abstains (p : Person) (pappa : Prop) := p=«rav-pappa» ∧ ¬pappa

def second (p : Person) (ashi : Prop) := p=«rav-ashi» ∧ ¬ashi

theorem majorityDoesNotGiveUnanimity (pappa : Prop) (ashi : Prop) (ravina : Prop) : abstains «rav-pappa» pappa → second «rav-ashi» ashi → ravina → (pappa ↔ ashi) ∧ ¬(ashi ↔ ravina) := by
  unfold abstains second at *
  grind

theorem permissionSurvivesMixedPractice (pappa : Prop) (ravina : Prop) : abstains «rav-pappa» pappa → ravina → ∀ allowed : Prop, ((pappa ∨ ravina) → allowed) → allowed ∧ ¬(allowed → pappa) := by
  unfold abstains at *
  grind

end Talmud.MortgageProducePractice
