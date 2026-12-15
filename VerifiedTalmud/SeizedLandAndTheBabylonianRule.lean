import VerifiedTalmud.Catalog
/-! 58b:7–9. Months held; the baraita requires twelve months, so any shorter holding is at most eleven months. First flag: the land is in Babylonia; second: the owner could have appealed to the court (בי דוואר) and did not. Since he did not go, he is presumed to have waived it. -/
namespace Talmud.SeizedLandAndTheBabylonianRule
open Catalog

def paragraph7 : List String := ["ת\"ר", "הבא", "מחמת", "חוב", "ומחמת", "אנפרות", "אין", "בו", "משום", "סיקריקון", "ואנפרות", "עצמה", "צריכה", "שתשהה", "שנים", "עשר", "חדש"]
def paragraph8 : List String := ["והאמרת", "אין", "בה", "משום", "סיקריקון", "ה\"ק", "סיקריקון", "עצמה", "צריכה", "שתשהה", "י\"ב", "חדש"]
def paragraph9 : List String := ["אמר", "רב", "יוסף", "נקטינן", "אין", "אנפרות", "בבבל", "והא", "קחזינן", "דאיכא", "אלא", "אימא", "אין", "דין", "אנפרות", "בבבל", "מ\"ט", "כיון", "דאיכא", "בי", "דוואר", "ולא", "אזיל", "קביל", "אימא", "אחולי", "אחיל"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev minMonths : Nat := 12
abbrev ruleApplies (inBabylonia ownerCouldAppeal : Bool) : Bool := !(inBabylonia && ownerCouldAppeal)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 30).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 7 = ["ואנפרות", "עצמה", "צריכה", "שתשהה", "שנים", "עשר", "חדש"]) ∧
    (minMonths = 12 ∧ (m < minMonths → m ≤ 11)) := by
  refine ⟨by decide, ?_⟩
  unfold minMonths
  omega

theorem consequence (c : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 41).take 4 = ["אין", "דין", "אנפרות", "בבבל"]) ∧
    (ruleApplies true true = false ∧ ruleApplies false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SeizedLandAndTheBabylonianRule
