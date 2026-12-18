import VerifiedTalmud.Catalog
/-! 21a:3. Ḥeresh. Three. -/
namespace Talmud.MnemonicDeafBoundTime
open Catalog

def words : List String := ["(סימן", "חרש", "חבש", "זמן)"]

abbrev keys2532 : List String := ["heresh","havash","zeman"]

theorem textualCase  :
    ((words.drop 0).take 2 = ["(סימן", "חרש"]) ∧
    (keys2532.head? = some "heresh") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["חבש", "זמן)"]) ∧
    (keys2532.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MnemonicDeafBoundTime
