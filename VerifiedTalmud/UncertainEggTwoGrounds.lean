import VerifiedTalmud.Catalog
/-! 3b:8. For Rav Yosef and Rabbi Yitzḥak the festival restriction is a decree. Reinterpret the single egg’s uncertainty as a possible disqualifying defect in its source. When only the festival creates the restriction, waiting can remove it. The reply about a defect therefore creates a new difficulty for the mixture clause at 3b:9–10. -/
namespace Talmud.UncertainEggTwoGrounds
open Catalog

def words : List String := ["(א\"ל)", "סיפא", "אתאן", "לספק", "טרפה"]

def context3bp7 : List String := ["אלא", "לרב", "יוסף", "ולרבי", "יצחק", "דאמרי", "משום", "גזרה", "ספיקא", "דרבנן", "היא", "וכל", "ספיקא", "דרבנן", "לקולא"]
def context3bp10 : List String := ["אלא", "אי", "אמרת", "ספק", "טרפה", "דבר", "שאין", "לו", "מתירין", "היא", "ותבטל", "ברובא"]
def strictForSingle (preparation suspectedDefect : Bool) := preparation || suspectedDefect
def laterPermitted (suspectedDefect : Bool) := !suspectedDefect
def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context3bp7.drop 1).take 2 = ["לרב", "יוסף"]) else
  if p = «rabbi-yitzhak» then decide ((context3bp7.drop 3).take 2 = ["ולרבי", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 1).take 4 = ["סיפא", "אתאן", "לספק", "טרפה"]) ∧
    (((context3bp7.drop 11).take 4 = ["וכל", "ספיקא", "דרבנן", "לקולא"] ∧ (context3bp10.drop 5).take 5 = ["דבר", "שאין", "לו", "מתירין", "היא"]) ∧ (strictForSingle false false = false ∧ strictForSingle false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (defect : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 3).take 2 = ["לספק", "טרפה"]) ∧
    (((context3bp7.drop 11).take 4 = ["וכל", "ספיקא", "דרבנן", "לקולא"] ∧ (context3bp10.drop 5).take 5 = ["דבר", "שאין", "לו", "מתירין", "היא"]) ∧ (strictForSingle false defect = true ↔ laterPermitted defect = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases defect <;> decide

end Talmud.UncertainEggTwoGrounds
