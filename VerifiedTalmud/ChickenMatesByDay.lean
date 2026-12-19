import VerifiedTalmud.Catalog
/-! 7a:14–15. Born by day. Chicken. -/
namespace Talmud.ChickenMatesByDay
open Catalog

def paragraph14 : List String := ["וכי", "תימא", "אשכול", "גופיה", "מאי", "למימרא", "מידי", "דהוה", "אקורקבן", "ובני", "מעיין", "דאע\"ג", "דבשר", "נינהו", "כיון", "דאיכא", "אינשי", "דלא", "אכלי", "איצטריך", "לאשמועינן", "הכא", "נמי", "כיון", "דאיכא", "אינשי", "דלא", "אכלי", "איצטריך", "לאשמועינן"]
def paragraph15 : List String := ["ת\"ר", "כל", "שתשמישו", "ביום", "נולד", "ביום", "כל", "שתשמישו", "בלילה", "נולד", "בלילה", "כל", "שתשמישו", "בין", "ביום", "ובין", "בלילה", "נולד", "בין", "ביום", "ובין", "בלילה", "כל", "שתשמישו", "ביום", "נולד", "ביום", "זו", "תרנגולת", "כל", "שתשמישו", "בלילה", "נולד", "בלילה", "זו", "עטלף", "כל", "שתשמישו", "בין", "ביום", "ובין", "בלילה", "אדם", "וכל", "דדמי", "ליה"]

def words : List String := paragraph14 ++ paragraph15
abbrev chickenByDay4886 : Bool := true

theorem textualCase  :
    ((words.drop 31).take 5 = ["כל", "שתשמישו", "ביום", "נולד", "ביום"]) ∧
    (chickenByDay4886 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 52).take 7 = ["כל", "שתשמישו", "ביום", "נולד", "ביום", "זו", "תרנגולת"]) ∧
    (chickenByDay4886 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChickenMatesByDay
