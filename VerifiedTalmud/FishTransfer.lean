import VerifiedTalmud.Catalog

namespace Talmud.FishTransfer
open Catalog

/- SOURCE: Chullin 75a:6–7.
MODELING: Hisda leaves open whether a classification transfers from terrestrial animals to fish. Model the possible failure of each implication separately without making empirical claims. -/

def fishTransfer (p : Person) (animal : Prop) (fish : Prop) (forward : Prop) (reverse : Prop) := p=«rav-chisda» ∧ ((forward → animal → fish) ∧ (reverse → fish → animal))

theorem criterion (animal : Prop) (fish : Prop) (forward : Prop) (reverse : Prop) (h : fishTransfer «rav-chisda» animal fish forward reverse) (u : forward) (v : reverse) : animal ↔ fish := by
  unfold fishTransfer at *
  grind

theorem consequence (animal : Prop) (forward : Prop) (reverse : Prop) : fishTransfer «rav-chisda» animal True forward reverse ∧ fishTransfer «rav-chisda» animal False forward reverse ↔ (animal → ¬forward) ∧ (¬animal → ¬reverse) := by
  unfold fishTransfer at *
  grind

end Talmud.FishTransfer
