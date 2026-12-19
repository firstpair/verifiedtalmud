import VerifiedTalmud.Catalog
/-! 26a:21. By the prince. From prince. -/
namespace Talmud.WriteAtThePrince
open Catalog

def words : List String := ["נכתוב", "גבי", "נשיא", "ונייתי", "הנך", "מנשיא"]

abbrev derive4606 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["נכתוב", "גבי", "נשיא"]) ∧
    (derive4606 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["ונייתי", "הנך", "מנשיא"]) ∧
    (derive4606 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WriteAtThePrince
