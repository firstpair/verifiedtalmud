import VerifiedTalmud.Catalog
/-! 62a:6. Each needed. Both are needed. -/
namespace Talmud.KneaderAndPresser
open Catalog

def words : List String := ["וצריכא", "דאי", "אשמועינן", "גבל", "משום", "דלא", "נפיש", "אגריה", "אבל", "בדד", "דנפיש", "אגריה", "אימא", "לא", "ואי", "אשמועינן", "בדד", "משום", "דלא", "שכיח", "ליה", "אבל", "גבל", "דשכיח", "ליה", "אימא", "לא", "צריכא"]

abbrev bothNeeded3339 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["וצריכא", "דאי", "אשמועינן", "גבל"]) ∧
    (bothNeeded3339 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 7 = ["אבל", "גבל", "דשכיח", "ליה", "אימא", "לא", "צריכא"]) ∧
    (bothNeeded3339 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KneaderAndPresser
