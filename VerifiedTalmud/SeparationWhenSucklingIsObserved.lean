import VerifiedTalmud.Catalog
/-! 116b:5. In this comparison intervention means separating a suckling animal from a nonkosher one when seen. Fix common occurrence as the question supposes and vary the response on observation. -/
namespace Talmud.SeparationWhenSucklingIsObserved
open Catalog

def words : List String := ["אי", "שכיחא", "אפילו", "גבי", "דידן", "ניחוש", "אנן", "דבדלינן", "מינייהו", "וכי", "חזינן", "להו", "מפרשינן", "להו", "לא", "גזרו", "בהו", "רבנן", "אינהו", "דלא", "בדילי", "מינייהו", "וכי", "חזו", "להו", "לא", "מפרשי", "להו", "גזרו", "בהו", "רבנן"]

abbrev decree (common intervenes : Bool) := common && !intervenes

theorem textualCase (c : Bool) :
    ((words.drop 0).take 6 = ["אי", "שכיחא", "אפילו", "גבי", "דידן", "ניחוש"] ∧
     (words.drop 9).take 9 = ["וכי", "חזינן", "להו", "מפרשינן", "להו", "לא", "גזרו", "בהו", "רבנן"]) ∧
    (decree c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (i : Bool) :
    ((words.drop 22).take 9 = ["וכי", "חזו", "להו", "לא", "מפרשי", "להו", "גזרו", "בהו", "רבנן"]) ∧
    (decree true i ≠ decree true true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SeparationWhenSucklingIsObserved
