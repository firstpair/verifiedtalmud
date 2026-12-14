import VerifiedTalmud.Catalog
/-! 30b:8–9. Restrict to the two contrasted classes, birds and previously consecrated animals. The two bars apply in opposite cases. The stated inclusion supplies an explicit counterexample to inferring exemption from the payment bar whenever a blemish does not disqualify. -/
namespace Talmud.ConsecratedAndBirdInferences
open Catalog

def paragraph8 : List String := ["מתני׳", "נתן", "לה", "מעות", "הרי", "אלו", "מותרין", "יינות", "ושמנים", "וסלתות", "וכל", "דבר", "שכיוצא", "בו", "קרב", "על", "גבי", "המזבח", "אסור", "נתן", "לה", "מוקדשין", "הרי", "אלו", "מותרין"]
def paragraph9 : List String := ["עופות", "הרי", "אלו", "אסורין", "שהיה", "בדין", "מה", "אם", "המוקדשין", "שהמום", "פוסל", "בהן", "אין", "אתנן", "ומחיר", "חל", "עליהן", "עוף", "שאין", "המום", "פוסל", "בו", "אינו", "דין", "שלא", "יהא", "אתנן", "ומחיר", "חל", "עליו", "תלמוד", "לומר", "(דברים", "כג,", "יט)", "לכל", "נדר", "להביא", "את", "העוף"]

def words : List String := paragraph8 ++ paragraph9
abbrev invalidatedByBlemish (bird : Bool) := !bird
abbrev paymentBar (bird : Bool) := bird

theorem textualCase (b : Bool) :
    ((words.drop 19).take 6 = ["נתן", "לה", "מוקדשין", "הרי", "אלו", "מותרין"] ∧
     (words.drop 25).take 4 = ["עופות", "הרי", "אלו", "אסורין"]) ∧
    (invalidatedByBlemish b = true ↔ paymentBar b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 42).take 5 = ["עוף", "שאין", "המום", "פוסל", "בו"] ∧
     (words.drop 60).take 5 = ["לכל", "נדר", "להביא", "את", "העוף"]) ∧
    (¬ (∀ b, invalidatedByBlemish b = false → paymentBar b = false)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have e := h true rfl
  contradiction

end Talmud.ConsecratedAndBirdInferences
