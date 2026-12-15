import VerifiedTalmud.Catalog
/-! 51a:14–15. The model tracks the designation daughter of a priest only. It leaves other consequences of marriage separate. The question distinguishes a condition on the father from an additional condition on the husband. -/
namespace Talmud.TheDaughtersStatusAndHerMarriage
open Catalog

def paragraph14 : List String := ["בת", "כהן", "אין", "לי", "אלא", "שניסת", "לכהן", "ניסת", "ללוי", "לישראל", "ולעובד", "כוכבים", "ולחלל", "לנתין", "ולממזר", "מניין", "תלמוד", "לומר", "בת", "איש", "כהן", "אף", "על", "פי", "שאינה", "כהנת"]
def paragraph15 : List String := ["משום", "דאינסבא", "להו", "להני", "לאו", "בת", "כהן", "היא", "ותו", "מידי", "כהנת", "לכהן", "כתיב"]

def words : List String := paragraph14 ++ paragraph15
abbrev daughter (fatherPriest _husbandPriest : Bool) := fatherPriest

theorem textualCase (h : Bool) :
    ((words.drop 16).take 10 = ["תלמוד", "לומר", "בת", "איש", "כהן", "אף", "על", "פי", "שאינה", "כהנת"]) ∧
    (daughter true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f : Bool) :
    ((words.drop 26).take 8 = ["משום", "דאינסבא", "להו", "להני", "לאו", "בת", "כהן", "היא"] ∧
     (words.drop 34).take 5 = ["ותו", "מידי", "כהנת", "לכהן", "כתיב"]) ∧
    (daughter f true = daughter f false ∧ daughter f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheDaughtersStatusAndHerMarriage
