import VerifiedTalmud.Catalog
/-! 23a:13. Parts: 0 the black, 1 the white. One refers to the black, the other to the white. -/
namespace Talmud.BlackOrWhiteOfTheEye
open Catalog

def words : List String := ["והא", "גבי", "מומין", "קתני", "לה", "את", "שגלגל", "עינו", "עגול", "כשל", "אדם", "לא", "קשיא", "הא", "באוכמא", "הא", "בציריא"]

abbrev blemish2543 (part : Nat) : Bool := part == 1

theorem textualCase  :
    ((words.drop 0).take 11 = ["והא", "גבי", "מומין", "קתני", "לה", "את", "שגלגל", "עינו", "עגול", "כשל", "אדם"]) ∧
    (blemish2543 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["לא", "קשיא", "הא", "באוכמא", "הא", "בציריא"]) ∧
    (blemish2543 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlackOrWhiteOfTheEye
