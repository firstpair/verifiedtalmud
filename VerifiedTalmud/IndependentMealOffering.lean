import VerifiedTalmud.Catalog

namespace Talmud.IndependentMealOffering
open Catalog
set_option autoImplicit false

def caseReport (p : Person) (i a d : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((i ∧ a → ¬d))

theorem necessary (i a d : Prop) (x : caseReport «rabbi-shimon-b-lakish» i a d) (h : d ∧ a) : ¬i ∧ ¬(caseReport «rabbi-shimon-b-lakish» True a d) := by
  unfold caseReport at *
  grind

theorem dispute (i a b : Prop) (x : caseReport «rabbi-shimon-b-lakish» i a True) (h : i) : ¬a ∧ caseReport «rabbi-shimon-b-lakish» False b True := by
  unfold caseReport at *
  grind

end Talmud.IndependentMealOffering
