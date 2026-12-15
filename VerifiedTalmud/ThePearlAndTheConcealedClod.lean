import VerifiedTalmud.Catalog
/-! 140b:17–18. Preserve the order of the rejected and preferred questions in the quoted advice. Count an object as shown once it has been revealed. The pearl is displayed first and the clod only later. -/
namespace Talmud.ThePearlAndTheConcealedClod
open Catalog

def paragraph17 : List String := ["וכי", "קא", "קארי", "אבבא", "איניש", "לא", "תימרון", "מנו", "אלא", "מני"]
def paragraph18 : List String := ["נקיט", "מרגניתא", "בחדא", "ידיה", "וכורא", "בחדא", "ידיה", "מרגניתא", "אחוי", "להו", "וכורא", "לא", "אחוי", "להו", "עד", "דמיצטערן", "והדר", "אחוי", "להו:"]

def words : List String := paragraph17 ++ paragraph18
abbrev forms := (paragraph17[7]?, paragraph17[9]?)
abbrev shown (pearl later : Bool) := pearl || later

theorem textualCase  :
    ((words.drop 5).take 5 = ["לא", "תימרון", "מנו", "אלא", "מני"]) ∧
    (forms = (some "מנו",some "מני") ∧ forms.1 ≠ forms.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 17).take 7 = ["מרגניתא", "אחוי", "להו", "וכורא", "לא", "אחוי", "להו"] ∧
     (words.drop 26).take 3 = ["והדר", "אחוי", "להו:"]) ∧
    (shown true t ≠ shown false t ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ThePearlAndTheConcealedClod
