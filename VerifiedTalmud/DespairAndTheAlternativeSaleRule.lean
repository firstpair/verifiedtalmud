import VerifiedTalmud.Catalog
/-! 68b:2–3. Hold a sale and other conditions fixed. The proposed inference assumes that liability requires prior despair. The alternative permits the same penalty even without despair. This tests the inference without adopting either rule. -/
namespace Talmud.DespairAndTheAlternativeSaleRule
open Catalog

def paragraph2 : List String := ["שהרי", "אמרה", "תורה", "טבח", "ומכר", "משלם", "תשלומי", "ארבעה", "וחמשה", "ודלמא", "לא", "אייאש", "אלא", "לאו", "משום", "דאמרי'", "סתם", "גניבה", "יאוש", "בעלים", "היא"]
def paragraph3 : List String := ["ודלמא", "אף", "על", "גב", "דלא", "אייאש"]

def words : List String := paragraph2 ++ paragraph3
abbrev penalty (requiresDespair despair : Bool) := !requiresDespair || despair

theorem textualCase (d : Bool) :
    ((words.drop 16).take 5 = ["סתם", "גניבה", "יאוש", "בעלים", "היא"]) ∧
    (penalty true d = true → d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 21).take 6 = ["ודלמא", "אף", "על", "גב", "דלא", "אייאש"]) ∧
    (penalty false false = true ∧ penalty true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DespairAndTheAlternativeSaleRule
