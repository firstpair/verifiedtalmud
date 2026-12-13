import VerifiedTalmud.Catalog

namespace Talmud.GiftHouseholds
open Catalog

/- SOURCE: Chullin 132a:4–5.
MODELING: Rav Pappa and Rav Yeimar are named beneficiaries through their wives. Compare their reported practice with Ulla’s ruling on gifts to a priest’s daughter. Assume the household route through an eligible wife, without extending the rule to unrelated recipients. -/

def exampleCase (p : Person) := p=«rav-pappa» ∨ p=«rav-yeimar»
def reachable (authority beneficiary : Person) (direct daughter : Prop) :=
  direct ∨ (authority=«ulla» ∧ exampleCase beneficiary ∧ daughter)

theorem common (d w : Prop) :
    (reachable «ulla» «rav-pappa» d w ∧ reachable «ulla» «rav-yeimar» d w) ↔ d ∨ w := by
  simp [reachable,exampleCase]

theorem necessary (p : Person) (d w : Prop) :
    (reachable «ulla» p d w ∧ ¬d) ↔ exampleCase p ∧ w ∧ ¬d := by
  unfold reachable
  grind

theorem reversed :
    ¬∃ f : Prop → Prop, ∀ d w, f (reachable «ulla» «rav-yeimar» d w) ↔ d := by
  rintro ⟨f,h⟩
  have a := h True False
  have b := h False True
  simp [reachable,exampleCase] at a b
  contradiction

end Talmud.GiftHouseholds
