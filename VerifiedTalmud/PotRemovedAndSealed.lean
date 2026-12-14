import VerifiedTalmud.Catalog
/-! 18b:3–4. The kettle must be off the fire and sealed, so that he will neither stoke nor stir; the first flag marks removal. Raw meat, which he forgets about, or fully cooked meat; partly cooked meat is forbidden. -/
namespace Talmud.PotRemovedAndSealed
open Catalog

def paragraph3 : List String := ["א\"ה", "מוגמר", "וגפרית", "נמי", "לגזור", "התם", "לא", "מחתי", "להו", "דאי", "מחתי", "סליק", "בהו", "קוטרא", "וקשי", "להו", "אונין", "של", "פשתן", "נמי", "ליגזור", "התם", "כיון", "דקשי", "להו", "זיקא", "לא", "מגלו", "ליה", "צמר", "ליורה", "ליגזור", "אמר", "שמואל", "ביורה", "עקורה", "וניחוש", "שמא", "מגיס", "בה", "בעקורה", "וטוחה"]
def paragraph4 : List String := ["והשתא", "דאמר", "מר", "גזירה", "שמא", "יחתה", "בגחלים", "האי", "קדרה", "חייתא", "שרי", "לאנוחה", "ע\"ש", "עם", "חשיכה", "בתנורא", "מ\"ט", "כיון", "דלא", "חזי", "לאורתא", "אסוחי", "מסח", "דעתיה", "מיניה", "ולא", "אתי", "לחתויי", "גחלים", "ובשיל", "שפיר", "דמי", "בשיל", "ולא", "בשיל", "אסיר", "ואי", "שדא", "ביה", "גרמא", "חייא", "שפיר", "דמי"]

def words : List String := paragraph3 ++ paragraph4
abbrev permittedAtDusk (removedFromFire sealed : Bool) := removedFromFire && sealed
abbrev mayPlaceInOven (raw fullyCooked : Bool) := raw || fullyCooked

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 32).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 40).take 2 = ["בעקורה", "וטוחה"]) ∧
    (permittedAtDusk true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 74).take 4 = ["בשיל", "ולא", "בשיל", "אסיר"]) ∧
    (mayPlaceInOven false false = false ∧ mayPlaceInOven true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.PotRemovedAndSealed
