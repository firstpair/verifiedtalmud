import VerifiedTalmud.Catalog
/-! 19a:6. The first flag says the liquid’s impurity is uncertain, the second that this tanna holds it impure in itself. Rabbi Meir rules it impure in itself. Same flags. The Gemara doubts it. The Hebrew reads לרבי אלעזר while the English says Rabbi Eliezer, so the module names no one. -/
namespace Talmud.DoesHeHoldUncertainLiquidImpure
open Catalog

def words : List String := ["ומי", "סבירא", "ליה", "לרבי", "אלעזר", "ליטמא", "טמא"]

abbrev impureItself (uncertainLiquid holdsImpure : Bool) : Bool := uncertainLiquid && holdsImpure

theorem textualCase (h : Bool) :
    ((words.drop 5).take 2 = ["ליטמא", "טמא"]) ∧
    (impureItself true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 0).take 3 = ["ומי", "סבירא", "ליה"]) ∧
    (impureItself false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DoesHeHoldUncertainLiquidImpure
