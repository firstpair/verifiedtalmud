import VerifiedTalmud.Catalog
/-! 45b:14–15. Under the surrounding mishna the intermediate case depends on demonstrated understanding. A positive examination distinguishes it from the earlier rule. A negative examination distinguishes it from the later period. Together the two outcomes single out the middle. -/
namespace Talmud.TheIntermediatePeriodForVowExamination
open Catalog

def paragraph14 : List String := ["איבעיא", "להו", "תוך", "זמן", "כלפני", "זמן", "או", "כלאחר", "זמן"]
def paragraph15 : List String := ["למאי", "הלכתא", "אי", "לנדרים", "לאו", "כלפני", "זמן", "דמיא", "ולאו", "כלאחר", "זמן", "דמיא"]

def words : List String := paragraph14 ++ paragraph15
inductive Period62 where | early | middle | late deriving DecidableEq
open Period62
abbrev valid62 (p : Period62) (understands : Bool) := p = late ∨ (p = middle ∧ understands = true)

theorem textualCase  :
    ((words.drop 2).take 7 = ["תוך", "זמן", "כלפני", "זמן", "או", "כלאחר", "זמן"] ∧
     (words.drop 11).take 6 = ["אי", "לנדרים", "לאו", "כלפני", "זמן", "דמיא"]) ∧
    (valid62 middle true ∧ ¬ valid62 early true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Period62) :
    ((words.drop 17).take 4 = ["ולאו", "כלאחר", "זמן", "דמיא"]) ∧
    ((valid62 p true ∧ ¬ valid62 p false) ↔ p = middle) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheIntermediatePeriodForVowExamination
