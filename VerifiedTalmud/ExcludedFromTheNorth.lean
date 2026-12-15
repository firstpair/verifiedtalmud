import VerifiedTalmud.Catalog
/-! 56a:4–5. They were a one-time offering, and one does not derive the law for all generations from a one-time event. The animal must stand in the north; the one who slaughters it need not. -/
namespace Talmud.ExcludedFromTheNorth
open Catalog

def paragraph4 : List String := ["וכי", "תימא", "אי", "לא", "מעטיה", "קרא", "הוה", "אמינא", "תיתי", "בבנין", "אב", "סמיכה", "גופה", "לישתוק", "קרא", "מיניה", "ותיתי", "בבנין", "אב", "אלא", "שעה", "מדורות", "לא", "ילפינן", "הכא", "נמי", "שעה", "מדורות", "לא", "ילפינן"]
def paragraph5 : List String := ["אלא", "אותו", "טעון", "צפון", "ואין", "השוחט", "עומד", "בצפון"]

def words : List String := paragraph4 ++ paragraph5
abbrev deriveForGenerations (fromOneTime forGenerations : Bool) : Bool := !(fromOneTime && forGenerations)
abbrev standsNorth (isAnimal kingsGoat : Bool) : Bool := isAnimal && kingsGoat

theorem textualCase  :
    ((words.drop 20).take 4 = ["שעה", "מדורות", "לא", "ילפינן"]) ∧
    (deriveForGenerations true true = false ∧ deriveForGenerations false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 7 = ["אותו", "טעון", "צפון", "ואין", "השוחט", "עומד", "בצפון"]) ∧
    (standsNorth true true = true ∧ standsNorth false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExcludedFromTheNorth
