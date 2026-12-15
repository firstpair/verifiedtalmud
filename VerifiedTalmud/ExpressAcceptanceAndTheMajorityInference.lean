import VerifiedTalmud.Catalog
/-! 69b:1–4. Ordinary represents independent confirmation that the exceptional condition is absent. Acceptance covers either outcome. Fix explicit acceptance and vary both factual confirmation and reliance on the proposed presumption. -/
namespace Talmud.ExpressAcceptanceAndTheMajorityInference
open Catalog

def paragraph1 : List String := ["ואמאי", "אימא", "איילונית", "היא", "ואדעתא", "דהכי", "לא", "קדיש", "אלא", "לאו", "דאמרינן", "זיל", "בתר", "רובא", "ורוב", "נשים", "לאו", "איילונית", "נינהו"]
def paragraph2 : List String := ["לא", "מאי", "חייב", "עליה", "דקתני", "קרבן"]
def paragraph3 : List String := ["והא", "מומתין", "על", "ידה", "קתני", "בבא", "עליה", "אביה"]
def paragraph4 : List String := ["והא", "אם", "בא", "עליה", "אחד", "מכל", "העריות", "קתני", "אלא", "הכא", "במאי", "עסקינן", "דקבלה", "עילויה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev established (accepted ordinary : Bool) := accepted || ordinary
abbrev usesMajority (accepted ordinary majority : Bool) := established accepted (ordinary || majority)

theorem textualCase (a o : Bool) :
    ((words.drop 11).take 3 = ["זיל", "בתר", "רובא"] ∧
     (words.drop 41).take 6 = ["אלא", "הכא", "במאי", "עסקינן", "דקבלה", "עילויה"]) ∧
    (usesMajority a o true ≠ usesMajority a o false ↔ a = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases o <;> decide

theorem consequence (o m : Bool) :
    ((words.drop 45).take 2 = ["דקבלה", "עילויה"]) ∧
    (established true o = true ∧ usesMajority true o m = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases m <;> decide

end Talmud.ExpressAcceptanceAndTheMajorityInference
