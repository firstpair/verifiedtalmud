import VerifiedTalmud.Catalog
/-! 44a:8. Yes. Fruit and tax. -/
namespace Talmud.PayFruitAndTax
open Catalog

def words : List String := ["ולשלומי", "פירי", "ולטסקא"]

abbrev pay4893 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ולשלומי"]) ∧
    (pay4893 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["פירי", "ולטסקא"]) ∧
    (pay4893 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PayFruitAndTax
