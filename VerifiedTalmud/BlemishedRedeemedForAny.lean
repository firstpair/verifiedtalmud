import VerifiedTalmud.Catalog
/-! 16a:1–2. The flag says whether blemished. Redeemed. -/
namespace Talmud.BlemishedRedeemedForAny
open Catalog

def paragraph1 : List String := ["לאתויי", "חלבו"]
def paragraph2 : List String := ["אמר", "מר", "אין", "נפדין", "תמימין", "ואין", "מתפיסן", "לכל", "זבח", "שירצה", "תמימים", "הוא", "דלא", "מיפרקי", "הא", "בעלי", "מומין", "מיפרקי", "לכל", "שירצה", "הוא", "דאין", "מתפיסן", "הא", "לאותו", "זבח", "מתפיסן"]

def words : List String := paragraph1 ++ paragraph2
abbrev redeemed5503 (blemished : Bool) : Bool := blemished

theorem textualCase  :
    ((words.drop 12).take 4 = ["תמימים", "הוא", "דלא", "מיפרקי"]) ∧
    (redeemed5503 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["הא", "בעלי", "מומין", "מיפרקי"]) ∧
    (redeemed5503 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlemishedRedeemedForAny
