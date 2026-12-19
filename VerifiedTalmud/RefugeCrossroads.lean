import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10a:24. The baraita calls for a refuge sign at the junction. The source does not identify a generation. Model the marked points as intersections on the prepared route to a refuge city. The continuation is 10b:1. -/
namespace Talmud.RefugeCrossroads
open Catalog

def words : List String := ["ומכוונות", "להם", "דרכים", "וכו':", "תניא", "ר'", "אליעזר", "בן", "יעקב", "אומר"]

def context10bp1 : List String := ["מקלט", "היה", "כתוב", "על", "פרשת", "דרכים", "כדי", "שיכיר", "הרוצח", "ויפנה", "לשם", "אמר", "רב", "כהנא", "מאי", "קרא", "(דברים", "יט,", "ג)", "תכין", "לך", "הדרך", "עשה", "[לך]", "הכנה", "לדרך"]
def needsDirection (onRoute crossroads : Bool) : Bool := onRoute && crossroads

def inPassage (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-makkot» then decide ((words.drop 5).take 4 = ["ר'", "אליעזר", "בן", "יעקב"]) else
  false

theorem textualCase  :
    (inPassage «eliezer-ben-yaakov-makkot» = true ∧
     (words.drop 0).take 10 = ["ומכוונות", "להם", "דרכים", "וכו':", "תניא", "ר'", "אליעזר", "בן", "יעקב", "אומר"]) ∧
    ((context10bp1.drop 0).take 11 = ["מקלט", "היה", "כתוב", "על", "פרשת", "דרכים", "כדי", "שיכיר", "הרוצח", "ויפנה", "לשם"] ∧ (needsDirection true true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (onRoute crossroads : Bool) :
    (inPassage «eliezer-ben-yaakov-makkot» = true ∧
     (words.drop 0).take 10 = ["ומכוונות", "להם", "דרכים", "וכו':", "תניא", "ר'", "אליעזר", "בן", "יעקב", "אומר"]) ∧
    ((context10bp1.drop 0).take 11 = ["מקלט", "היה", "כתוב", "על", "פרשת", "דרכים", "כדי", "שיכיר", "הרוצח", "ויפנה", "לשם"] ∧ (needsDirection onRoute crossroads = true ↔ onRoute = true ∧ crossroads = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases onRoute <;> cases crossroads <;> decide

end Talmud.RefugeCrossroads
