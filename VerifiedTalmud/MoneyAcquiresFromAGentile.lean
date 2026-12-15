import VerifiedTalmud.Catalog
/-! 13a:14–15. The flags mark payment of money and pulling the animal. By the gentiles’ law the payment alone acquires, so the animal is obligated in the firstborn offering even before he pulled it. A gentile’s person is acquired by a Jew with money (Leviticus 25:46), so his property is acquired with money all the more; payment acquires whether or not the animal was pulled. -/
namespace Talmud.MoneyAcquiresFromAGentile
open Catalog

def paragraph14 : List String := ["אמר", "מר", "ישראל", "שנתן", "מעות", "לעובד", "כוכבים", "בדיניהם", "אף", "על", "פי", "שלא", "משך", "קנה", "וחייבת", "בבכורה"]
def paragraph15 : List String := ["מאי", "בדיניהם", "אי", "נימא", "בדיניהם", "דגופיה", "דאתי", "בקל", "וחומר", "אם", "גופיה", "קני", "ליה", "ישראל", "בכסף", "דכתיב", "(ויקרא", "כה,", "מו)", "לרשת", "אחוזה"]

def words : List String := paragraph14 ++ paragraph15
abbrev acquires (paidMoney pulled : Bool) : Bool := paidMoney || pulled

theorem textualCase  :
    ((words.drop 8).take 6 = ["אף", "על", "פי", "שלא", "משך", "קנה"]) ∧
    (acquires true false = true ∧ acquires false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 25).take 6 = ["אם", "גופיה", "קני", "ליה", "ישראל", "בכסף"]) ∧
    (acquires true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MoneyAcquiresFromAGentile
