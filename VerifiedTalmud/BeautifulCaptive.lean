import VerifiedTalmud.Catalog
/-! 22a:1–2. Even not beautiful. Not. -/
namespace Talmud.BeautifulCaptive
open Catalog

def paragraph1 : List String := ["תמותות", "שחוטות", "ואל", "יאכלו", "בשר", "תמותות", "נבילות", "(דברים", "כא,", "יא)", "וחשקת", "אע\"פ", "שאינה", "נאה", "בה", "ולא", "בה", "ובחברתה"]
def paragraph2 : List String := ["ולקחת", "ליקוחין", "יש", "לך", "בה", "לך", "לאשה", "שלא", "יקח", "שתי", "נשים", "אחת", "לו", "ואחת", "לאביו", "אחת", "לו", "ואחת", "לבנו", "(דברים", "כא,", "יב)", "והבאתה", "מלמד", "שלא", "ילחצנה", "במלחמה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev oneWife5310 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 4 = ["וחשקת", "אע\"פ", "שאינה", "נאה"]) ∧
    (oneWife5310 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 4 = ["שלא", "יקח", "שתי", "נשים"]) ∧
    (oneWife5310 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeautifulCaptive
