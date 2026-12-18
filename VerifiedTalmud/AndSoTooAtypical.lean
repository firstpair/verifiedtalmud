import VerifiedTalmud.Catalog
/-! 56b:1–5. Number the readings: 0 any manner, 1 initial stage, 2 atypical intercourse with arayot, 3 atypical intercourse with those under a prohibition. Atypical intercourse with those under an ordinary prohibition. -/
namespace Talmud.AndSoTooAtypical
open Catalog

def paragraph1 : List String := ["ואנהרינהו", "לעיינין", "ממתניתין", "אשת", "ישראל", "שנאנסה", "אע\"פ", "שמותרת", "לבעלה", "פסולה", "לכהונה", "ותנא", "תונא", "וכן", "הבא", "על", "אחת", "מכל", "העריות", "האמורות", "בתורה", "או", "פסולות"]
def paragraph2 : List String := ["מאי", "וכן", "מאי", "לאו", "לא", "שנא", "בשוגג", "ולא", "שנא", "במזיד", "ולא", "שנא", "באונס", "ולא", "שנא", "ברצון", "וקתני", "פסלה"]
def paragraph3 : List String := ["לא", "מאי", "וכן", "אהעראה", "העראה", "דמאן", "אילימא", "דעריות", "למימרא", "דעריות", "ילפי'", "מיבמה", "אדרבה", "יבמה", "ילפינן", "מעריות", "דעיקר", "העראה", "בעריות", "כתיב"]
def paragraph4 : List String := ["אלא", "מאי", "וכן", "אשלא", "כדרכה", "דעריות", "אדרבה", "עיקר", "משכבי", "אשה", "בעריות", "כתיב"]
def paragraph5 : List String := ["אלא", "מאי", "וכן", "אשלא", "כדרכה", "דחייבי", "לאוין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev reading2260 (k : Nat) : Bool := k == 3

theorem textualCase  :
    ((words.drop 41).take 4 = ["לא", "מאי", "וכן", "אהעראה"]) ∧
    (reading2260 1 = false ∧ reading2260 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 73).take 7 = ["אלא", "מאי", "וכן", "אשלא", "כדרכה", "דחייבי", "לאוין"]) ∧
    (reading2260 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AndSoTooAtypical
