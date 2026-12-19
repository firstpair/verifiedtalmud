import VerifiedTalmud.Catalog
/-! 7b:1–2. Asked. Dear in Nisan, cheap in Tishrei. -/
namespace Talmud.LandPricesNisanTishrei
open Catalog

def paragraph1 : List String := ["אפילו", "פורתא", "נמי", "לא", "ליספו", "ליה"]
def paragraph2 : List String := ["ואמר", "מר", "עלה", "לא", "צריכא", "דביומי", "ניסן", "יקרא", "ארעתא", "וביומי", "תשרי", "זל", "ארעתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev differ4038 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["אפילו", "פורתא", "נמי", "לא", "ליספו", "ליה"]) ∧
    (differ4038 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 8 = ["דביומי", "ניסן", "יקרא", "ארעתא", "וביומי", "תשרי", "זל", "ארעתא"]) ∧
    (differ4038 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LandPricesNisanTishrei
