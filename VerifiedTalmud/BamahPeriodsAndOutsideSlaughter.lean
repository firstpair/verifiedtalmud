import VerifiedTalmud.Catalog
/-! 51b:4–6. The flags say whether the animal was consecrated while private altars were permitted and whether it was offered once they were forbidden. Whoever sacrifices on a private altar when it is forbidden is treated as slaughtering in the open field. -/
namespace Talmud.BamahPeriodsAndOutsideSlaughter
open Catalog

def paragraph4 : List String := ["מכאן", "ואילך", "הוא", "מדבר", "בקדשים", "שהקדישן", "בשעת", "היתר", "הבמות", "והקריבן", "בשעת", "איסור", "הבמות"]
def paragraph5 : List String := ["שנאמר", "(ויקרא", "יז,", "ה)", "למען", "אשר", "יביאו", "בני", "ישראל", "את", "זבחיהם", "אשר", "הם", "זובחים", "שהתרתי", "לך", "כבר", "על", "פני", "השדה", "מלמד", "שכל", "הזובח", "בבמה", "בשעת", "איסור", "הבמות", "מעלה", "עליו", "הכתוב", "כאילו", "הוא", "זובח", "על", "פני", "השדה"]
def paragraph6 : List String := ["והביאום", "לה'", "זו", "מצות", "עשה", "ומצות", "לא", "תעשה", "מנין", "ת\"ל", "(ויקרא", "יז,", "ז)", "ולא", "יזבחו", "עוד", "את", "זבחיהם"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev outside2349 (consecratedWhenPermitted offeredWhenForbidden : Bool) : Bool := offeredWhenForbidden

theorem textualCase  :
    ((words.drop 0).take 13 = ["מכאן", "ואילך", "הוא", "מדבר", "בקדשים", "שהקדישן", "בשעת", "היתר", "הבמות", "והקריבן", "בשעת", "איסור", "הבמות"]) ∧
    (outside2349 true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 33).take 16 = ["מלמד", "שכל", "הזובח", "בבמה", "בשעת", "איסור", "הבמות", "מעלה", "עליו", "הכתוב", "כאילו", "הוא", "זובח", "על", "פני", "השדה"]) ∧
    (outside2349 c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BamahPeriodsAndOutsideSlaughter
