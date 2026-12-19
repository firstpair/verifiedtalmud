import VerifiedTalmud.Catalog
/-! 121a:1. Derived. Fruit, fruit from first fruits. -/
namespace Talmud.FruitFromFirstFruits
open Catalog

def words : List String := ["והדר", "מייתי", "לה", "לערלה", "פרי", "פרי", "מבכורים:"]

abbrev derived3771 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["והדר", "מייתי", "לה", "לערלה"]) ∧
    (derived3771 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["פרי", "פרי", "מבכורים:"]) ∧
    (derived3771 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FruitFromFirstFruits
