import VerifiedTalmud.Catalog
/-! 97a:9–10. Leftover matters. Asked. -/
namespace Talmud.SoldWithoutNeedingMoney
open Catalog

def paragraph9 : List String := ["ודלמא", "עצה", "טובה", "קא", "משמע", "לן", "דלא", "ליקרו", "לה", "הדרינתא", "א\"כ", "ליתני", "גובה", "כתובתה", "מן", "השאר", "מאי", "סמך", "לה", "שמע", "מינה", "שיירא", "אין", "לא", "שיירא", "לא"]
def paragraph10 : List String := ["איבעיא", "להו", "זבין", "ולא", "איצטריכו", "ליה", "זוזי", "הדרי", "זביני", "או", "לא", "הדרי", "זביני"]

def words : List String := paragraph9 ++ paragraph10
abbrev asked5077 : Bool := true

theorem textualCase  :
    ((words.drop 19).take 7 = ["שמע", "מינה", "שיירא", "אין", "לא", "שיירא", "לא"]) ∧
    (asked5077 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 11 = ["זבין", "ולא", "איצטריכו", "ליה", "זוזי", "הדרי", "זביני", "או", "לא", "הדרי", "זביני"]) ∧
    (asked5077 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoldWithoutNeedingMoney
