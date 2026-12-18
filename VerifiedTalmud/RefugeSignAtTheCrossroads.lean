import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 10b:1. The first flag marks the sign “refuge” at the fork, the second a killer who already knows the way. The sign lets him recognize the road and turn there. Without a sign or prior knowledge the killer would not find the road; “prepare the way” requires making preparation for it. -/
namespace Talmud.RefugeSignAtTheCrossroads
open Catalog

def words : List String := ["מקלט", "היה", "כתוב", "על", "פרשת", "דרכים", "כדי", "שיכיר", "הרוצח", "ויפנה", "לשם", "אמר", "רב", "כהנא", "מאי", "קרא", "(דברים", "יט,", "ג)", "תכין", "לך", "הדרך", "עשה", "[לך]", "הכנה", "לדרך"]

abbrev reachesRefuge (signAtFork knowsWay : Bool) : Bool := signAtFork || knowsWay


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 12).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (k : Bool) :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    (((words.drop 0).take 6 = ["מקלט", "היה", "כתוב", "על", "פרשת", "דרכים"]) ∧
    (reachesRefuge true k = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    (((words.drop 19).take 3 = ["תכין", "לך", "הדרך"]) ∧
    (reachesRefuge false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RefugeSignAtTheCrossroads
