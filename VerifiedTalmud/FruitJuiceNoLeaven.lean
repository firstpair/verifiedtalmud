import VerifiedTalmud.Catalog
/-! 35b:1. Fruit. No. -/
namespace Talmud.FruitJuiceNoLeaven
open Catalog

def words : List String := ["ומי", "פירות", "אין", "מחמיצין:"]

abbrev leavens5565 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["ומי", "פירות"]) ∧
    (leavens5565 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["אין", "מחמיצין:"]) ∧
    (leavens5565 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FruitJuiceNoLeaven
