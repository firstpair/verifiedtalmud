import VerifiedTalmud.Catalog
/-! 133b:1–2. The flag says whether the gentile sits in the shop. They say he buys meat. -/
namespace Talmud.GentileInTheButcherShop
open Catalog

def paragraph1 : List String := ["הכא", "במאי", "עסקינן", "דיתיב", "עובד", "כוכבים", "אמסחתא"]
def paragraph2 : List String := ["דכותה", "גבי", "כהן", "דיתיב", "אמסחתא", "אמאי", "צריך", "לרשום", "דאמרי", "בשרא", "קא", "זבין", "אי", "הכי", "עובד", "כוכבים", "נמי", "אמרי", "בשרא", "קא", "זבין"]

def words : List String := paragraph1 ++ paragraph2
abbrev mustMark3333 (sitsInShop : Bool) : Bool := !sitsInShop

theorem textualCase  :
    ((words.drop 3).take 4 = ["דיתיב", "עובד", "כוכבים", "אמסחתא"]) ∧
    (mustMark3333 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["דאמרי", "בשרא", "קא", "זבין"]) ∧
    (mustMark3333 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileInTheButcherShop
