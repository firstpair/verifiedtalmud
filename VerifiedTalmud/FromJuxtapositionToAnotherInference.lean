import VerifiedTalmud.Catalog
/-! 49b:20–24. The extra occurrences of most sacred prevent the difference concerning karet from functioning as a rebuttal. Within consecrated matters the explicit northern requirement supports the bar on a second step by verbal analogy. The following statement distinguishes a fortiori reasoning. -/
namespace Talmud.FromJuxtapositionToAnotherInference
open Catalog

def paragraph20 : List String := ["דאם", "כן", "לא", "יאמר", "צפונה", "באשם", "ותיתי", "בג\"ש", "דקדשי", "קדשים", "מחטאות"]
def paragraph21 : List String := ["לאו", "למימרא", "דדבר", "הלמד", "בהיקש", "אין", "חוזר", "ומלמד", "בגזירה", "שוה"]
def paragraph22 : List String := ["ודלמא", "משום", "דאיכא", "למיפרך", "מה", "לחטאת", "שכן", "מכפרת", "על", "חייבי", "כריתות"]
def paragraph23 : List String := ["קדשי", "קדשים", "יתירי", "כתיבי:"]
def paragraph24 : List String := ["דבר", "הלמד", "מהיקש", "חוזר", "ומלמד", "בקל", "וחומר"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev rebut246 (difference extra : Bool) := difference && !extra
abbrev teach246 (fortiori : Bool) := if fortiori then "allowed" else "blocked"

theorem textualCase (d : Bool) :
    ((words.drop 25).take 7 = ["מה", "לחטאת", "שכן", "מכפרת", "על", "חייבי", "כריתות"] ∧
     (words.drop 32).take 4 = ["קדשי", "קדשים", "יתירי", "כתיבי:"]) ∧
    (rebut246 d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 13).take 8 = ["דדבר", "הלמד", "בהיקש", "אין", "חוזר", "ומלמד", "בגזירה", "שוה"] ∧
     (words.drop 36).take 7 = ["דבר", "הלמד", "מהיקש", "חוזר", "ומלמד", "בקל", "וחומר"]) ∧
    (teach246 false = "blocked" ∧ teach246 true = "allowed") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromJuxtapositionToAnotherInference
