import VerifiedTalmud.Catalog
/-! 116b:7–8. Model the schools as collective speakers. Hold the location restriction in place while varying the harvest, including barley and fruit. After generalizing over harvests, Beit Shammai proposes treating the country of the incident as incidental too. Hold the other conditions for testimony fixed. -/
namespace Talmud.WheatHarvestAndTheCountryOfTheIncident
open Catalog

def paragraph7 : List String := ["גמ׳", "תניא", "אמרו", "להם", "בית", "שמאי", "לבית", "הלל", "לדבריכם", "אין", "לי", "אלא", "קציר", "חטים", "קציר", "שעורים", "מנין", "ואין", "לי", "אלא", "קוצר", "בוצר", "מוסק", "גודר", "עודר", "מנין"]
def paragraph8 : List String := ["אלא", "מעשה", "שהיה", "בקציר", "והוא", "הדין", "לכולהו", "הכא", "נמי", "מעשה", "שהיה", "באותה", "מדינה", "והוא", "הדין", "לכולהו"]

def words : List String := paragraph7 ++ paragraph8
abbrev admitted1980 (wheat sameCountry widenCrop widenPlace : Bool) := (wheat || widenCrop) && (sameCountry || widenPlace)

theorem textualCase (w l : Bool) :
    ((words.drop 4).take 13 = ["בית", "שמאי", "לבית", "הלל", "לדבריכם", "אין", "לי", "אלא", "קציר", "חטים", "קציר", "שעורים", "מנין"]) ∧
    (admitted1980 w l false false ≠ admitted1980 w l true false ↔ w = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

theorem consequence (w l : Bool) :
    ((words.drop 26).take 16 = ["אלא", "מעשה", "שהיה", "בקציר", "והוא", "הדין", "לכולהו", "הכא", "נמי", "מעשה", "שהיה", "באותה", "מדינה", "והוא", "הדין", "לכולהו"]) ∧
    (admitted1980 w l true false ≠ admitted1980 w l true true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

end Talmud.WheatHarvestAndTheCountryOfTheIncident
