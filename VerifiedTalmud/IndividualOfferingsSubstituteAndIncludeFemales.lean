import VerifiedTalmud.Catalog
/-! 14a:1–2. The first flag says the offering is an individual’s, the second that the owner declared a substitute. Communal offerings never effect substitution. The first flag says the offering is an individual’s, the second that the animal is male. Individual offerings take males or females; communal offerings only males. -/
namespace Talmud.IndividualOfferingsSubstituteAndIncludeFemales
open Catalog

def paragraph1 : List String := ["מתני׳", "יש", "בקרבנות", "יחיד", "שאין", "בקרבנות", "הציבור", "ויש", "בקרבנות", "הציבור", "שאין", "בקרבנות", "היחיד", "שקרבנות", "היחיד", "עושין", "תמורה", "ואין", "קרבנות", "הציבור", "עושין", "תמורה"]
def paragraph2 : List String := ["קרבנות", "היחיד", "נוהגות", "בין", "בזכרים", "בין", "בנקבות", "וקרבנות", "הציבור", "אין", "נוהגין", "אלא", "בזכרים", "קרבנות", "היחיד", "חייבין", "באחריותן", "ובאחריות", "נסכיהם", "וקרבנות", "הציבור", "אין", "חייבין", "באחריותן", "ולא", "באחריות", "נסכיהן", "אבל", "חייבין", "באחריות", "נסכיהן", "משקרב", "הזבח"]

def words : List String := paragraph1 ++ paragraph2
abbrev substitutionTakes (individualOffering declared : Bool) : Bool := individualOffering && declared
abbrev fitAnimal (individualOffering male : Bool) : Bool := individualOffering || male

theorem textualCase (a b : Bool) :
    ((words.drop 13).take 9 = ["שקרבנות", "היחיד", "עושין", "תמורה", "ואין", "קרבנות", "הציבור", "עושין", "תמורה"]) ∧
    (substitutionTakes a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 22).take 13 = ["קרבנות", "היחיד", "נוהגות", "בין", "בזכרים", "בין", "בנקבות", "וקרבנות", "הציבור", "אין", "נוהגין", "אלא", "בזכרים"]) ∧
    (fitAnimal a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.IndividualOfferingsSubstituteAndIncludeFemales
