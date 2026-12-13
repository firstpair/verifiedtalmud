import VerifiedTalmud.Catalog

namespace Talmud.HouseholdSilks
open Catalog

/- SOURCE: Bava Batra 143b:4.
MODELING: Track cloth otherwise suitable for daughters. Compare Ami's allocation by suitability with the two ensuing qualifications regarding daughters-in-law and unmarried daughters. -/

def initial (p : Person) (suitable : Prop) := p=«rabbi-ammi» ∧ suitable

def finalGift (suitable : Prop) (daughterInLaw : Prop) (unmarried : Prop) := suitable ∧ (¬daughterInLaw ∨ unmarried)

theorem displacement (suitable : Prop) (daughterInLaw : Prop) (unmarried : Prop) : initial «rabbi-ammi» suitable ∧ ¬finalGift suitable daughterInLaw unmarried ↔ suitable ∧ daughterInLaw ∧ ¬unmarried := by
  unfold initial finalGift at *
  grind

theorem effectOfMarriage (suitable : Prop) (daughterInLaw : Prop) : ¬(finalGift suitable daughterInLaw True ↔ finalGift suitable daughterInLaw False) ↔ initial «rabbi-ammi» suitable ∧ daughterInLaw := by
  unfold initial finalGift at *
  grind

end Talmud.HouseholdSilks
