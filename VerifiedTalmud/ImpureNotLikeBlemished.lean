import VerifiedTalmud.Catalog
/-! 100b:13–14. Obvious. Not like blemished. -/
namespace Talmud.ImpureNotLikeBlemished
open Catalog

def paragraph13 : List String := ["פשיטא", "קדושת", "הגוף", "נינהו"]
def paragraph14 : List String := ["איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "ובעל", "מום", "איקרי", "טמא", "טמא", "נמי", "כבעל", "מום", "דמי", "ואף", "על", "גב", "דקדוש", "קדושת", "הגוף", "כי", "נפיל", "ביה", "מום", "מיפריק", "הני", "נמי", "ליפרוק", "קמשמע", "לן", "דלאו", "כי", "האי", "טמא", "קרייה", "רחמנא", "לבעל", "מום"]

def words : List String := paragraph13 ++ paragraph14
abbrev redeemed4860 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 4 = ["פשיטא", "קדושת", "הגוף", "נינהו"]) ∧
    (redeemed4860 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 8 = ["דלאו", "כי", "האי", "טמא", "קרייה", "רחמנא", "לבעל", "מום"]) ∧
    (redeemed4860 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureNotLikeBlemished
