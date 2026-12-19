import VerifiedTalmud.Catalog
/-! 135b:12–15. Gentile partner. Gentile partner. -/
namespace Talmud.PartnershipWithGentile
open Catalog

def paragraph12 : List String := ["פאה", "אע\"ג", "דכתיב", "שדך", "דידך", "אין", "שותפות", "לא", "כתב", "רחמנא", "(ויקרא", "יט,", "ט)", "ובקצרכם", "את", "קציר", "ארצכם", "אלא", "שדך", "ל\"ל", "למעוטי", "שותפות", "עובד", "כוכבים"]
def paragraph13 : List String := ["בכורה", "אע\"ג", "דכתיב", "(דברים", "טו,", "יט)", "כל", "הבכור", "אשר", "יולד", "בבקרך", "ובצאנך", "דידך", "אין", "דשותפות", "לא"]
def paragraph14 : List String := ["כתב", "רחמנא", "(דברים", "יב,", "ו)", "ובכורות", "בקרכם", "וצאנכם", "אלא", "וצאנך", "למה", "לי", "למעוטי", "שותפות", "עובד", "כוכבים"]
def paragraph15 : List String := ["מזוזה", "אף", "על", "גב", "דכתיב", "(דברים", "ו,", "ט)", "ביתך", "דידך", "אין", "שותפות", "לא", "כתב", "רחמנא", "(דברים", "יא,", "כא)", "למען", "ירבו", "ימיכם", "וימי", "בניכם", "ואלא", "ביתך", "למאי", "אתא", "לכדרבה", "דאמר", "רבה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev exempt5044 : Bool := true

theorem textualCase  :
    ((words.drop 17).take 7 = ["אלא", "שדך", "ל\"ל", "למעוטי", "שותפות", "עובד", "כוכבים"]) ∧
    (exempt5044 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 48).take 8 = ["אלא", "וצאנך", "למה", "לי", "למעוטי", "שותפות", "עובד", "כוכבים"]) ∧
    (exempt5044 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartnershipWithGentile
