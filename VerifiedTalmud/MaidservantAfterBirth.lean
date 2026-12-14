import VerifiedTalmud.Catalog
/-! 7b:12–13. The verse’s word “woman” includes the convert and the maidservant. The general rule about slaves covers only commandments shared by men and women, and childbirth is not shared. -/
namespace Talmud.MaidservantAfterBirth
open Catalog

def paragraph12 : List String := ["גמ׳", "שפחה", "מנלן", "דת\"ר", "(ויקרא", "יב,", "ב)", "בני", "ישראל", "אין", "לי", "אלא", "בני", "ישראל", "גיורת", "ושפחה", "מנין", "ת\"ל", "(ויקרא", "יב,", "ב)", "אשה"]
def paragraph13 : List String := ["מאי", "וכן", "שפחה", "ס\"ד", "אמינא", "כי", "אמרינן", "כל", "מצות", "שהאשה", "חייבת", "בה", "עבד", "חייב", "בה", "ה\"מ", "בדבר", "ששוה", "בין", "איש", "ובין", "אשה", "אבל", "יולדת", "דבנשים", "איתא", "באנשים", "ליתא", "אימא", "לא", "תחייב", "שפחה", "אהכי", "תנא", "שפחה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev included (_bornIsraelite woman : Bool) := woman
abbrev generalRuleCovers (appliesToMen appliesToWomen : Bool) := appliesToMen && appliesToWomen

theorem textualCase (i : Bool) :
    ((words.drop 14).take 3 = ["גיורת", "ושפחה", "מנין"]) ∧
    (included i true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    ((words.drop 44).take 6 = ["אבל", "יולדת", "דבנשים", "איתא", "באנשים", "ליתא"]) ∧
    (generalRuleCovers false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaidservantAfterBirth
