import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 62b:5-8. Abaye challenges Rabbah’s debt explanation using the contrast between existing stock and lack of stock.
MODEL: Hold the market quotation fixed. Compare allowing existing stock under debt conversion to the proposed objection from lack of a new cash advance.
-/
namespace Talmud.MarketRateDebtObjection
open Catalog

def test (v : Person) (d s : Prop) := v=«rabbah-b-nachmani» ∧ (¬d ∨ s) ∨ v=«abaye» ∧ ¬d

theorem criterion (d s : Prop) :
    test «rabbah-b-nachmani» d s ∧ ¬test «abaye» d s ↔ d ∧ s := by
  simp [test,«rabbah-b-nachmani»,«abaye»] at * <;> grind

theorem boundary (d s : Prop) :
    ¬(test «rabbah-b-nachmani» d s ↔ test «rabbah-b-nachmani» d (¬s)) ↔ d := by
  simp [test,«rabbah-b-nachmani»,«abaye»] at * <;> grind

end Talmud.MarketRateDebtObjection
