import VerifiedTalmud.Catalog
/-! 40a:7. Assume the promise of well-being and long life qualifies the precept for the list. Completeness would then require its inclusion. With the precept absent, retaining completeness requires rejecting the proposed qualification. This identifies the force of the rejoinder without deciding the subsequent explanation. -/
namespace Talmud.TheOmittedMotherBirdPrecept
open Catalog

def words : List String := ["בשילוח", "הקן", "נמי", "כתיב", "(דברים", "כב,", "ז)", "למען", "ייטב", "לך", "והארכת", "ימים", "ליתני", "נמי", "הא", "תנא", "ושייר", "תני", "תנא", "אלו", "דברים", "ואת", "אמרת", "תנא", "ושייר"]

abbrev complete175 (qualifies listed : Bool) := qualifies = true → listed = true

theorem textualCase (l : Bool) :
    ((words.drop 0).take 4 = ["בשילוח", "הקן", "נמי", "כתיב"] ∧
     (words.drop 7).take 8 = ["למען", "ייטב", "לך", "והארכת", "ימים", "ליתני", "נמי", "הא"]) ∧
    (complete175 true l ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (q : Bool) :
    ((words.drop 15).take 2 = ["תנא", "ושייר"] ∧
     (words.drop 17).take 8 = ["תני", "תנא", "אלו", "דברים", "ואת", "אמרת", "תנא", "ושייר"]) ∧
    (complete175 q false ↔ q = false) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.TheOmittedMotherBirdPrecept
