import VerifiedTalmud.Catalog
/-! 67b:4–5. The flag says whether he was born in your land. Only those born in your land. -/
namespace Talmud.FollowTheMaleAmongTheNations
open Catalog

def paragraph4 : List String := ["מאי", "באומות", "הלך", "אחר", "הזכר", "כדתניא", "מנין", "לא'", "מן", "האומות", "שבא", "על", "הכנענית", "והוליד", "בן", "שאתה", "רשאי", "לקנותו", "בעבד"]
def paragraph5 : List String := ["תלמוד", "לומר", "(ויקרא", "כה,", "מה)", "וגם", "מבני", "התושבים", "הגרים", "עמכם", "מהם", "תקנו", "יכול", "אף", "עבד", "שבא", "על", "שפחה", "מן", "האומות", "והוליד", "בן", "שאתה", "רשאי", "לקנותו", "בעבד", "ת\"ל", "(ויקרא", "כה,", "מה)", "אשר", "הולידו", "בארצכם", "מן", "הנולדין", "בארצכם", "ולא", "מן", "הגרים", "בארצכם"]

def words : List String := paragraph4 ++ paragraph5
abbrev buyable2635 (bornInLand : Bool) : Bool := bornInLand

theorem textualCase  :
    ((words.drop 6).take 13 = ["מנין", "לא'", "מן", "האומות", "שבא", "על", "הכנענית", "והוליד", "בן", "שאתה", "רשאי", "לקנותו", "בעבד"]) ∧
    (buyable2635 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 52).take 7 = ["מן", "הנולדין", "בארצכם", "ולא", "מן", "הגרים", "בארצכם"]) ∧
    (buyable2635 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FollowTheMaleAmongTheNations
