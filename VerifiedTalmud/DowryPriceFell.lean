import VerifiedTalmud.Catalog
/-! 74b:3–4. The flag marks a stipulation for the highest market, that is, the most goods per coin. Money alone does not acquire, so the ruling is about who bears the formula “He who exacted payment”: the seller if the term was fixed, the buyer if not. -/
namespace Talmud.DowryPriceFell
open Catalog

def paragraph3 : List String := ["ההוא", "גברא", "דיהיב", "זוזי", "לנדוניא", "דבי", "חמוה", "לסוף", "זל", "נדוניא", "אתו", "לקמיה", "דרב", "פפא", "אמר", "ליה", "אי", "פסקת", "עמו", "כשער", "הגבוה", "שקיל", "כהשתא", "ואי", "לא", "שקיל", "כי", "מעיקרא"]
def paragraph4 : List String := ["אמרו", "ליה", "רבנן", "לרב", "פפא", "ואי", "לא", "פסק", "שקיל", "כמעיקרא", "מעות", "נינהו", "ומעות", "לא", "קנו", "אמר", "להו", "אנא", "נמי", "לקבולי", "עליה", "מי", "שפרע", "קא", "אמינא", "אי", "פסק", "כשער", "הגבוה", "מוכר", "קא", "הדר", "ביה", "מקבל", "עליה", "מוכר", "מי", "שפרע", "אי", "לא", "פסק", "לוקח", "קא", "הדר", "ביה", "מקבל", "עליה", "לוקח", "מי", "שפרע"]

def words : List String := paragraph3 ++ paragraph4
abbrev takesAtCurrentPrice (fixedAtHighMarket : Bool) := fixedAtHighMarket
abbrev curseFallsOnSeller (fixedAtHighMarket : Bool) := fixedAtHighMarket

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 12).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 16).take 12 = ["אי", "פסקת", "עמו", "כשער", "הגבוה", "שקיל", "כהשתא", "ואי", "לא", "שקיל", "כי", "מעיקרא"]) ∧
    (takesAtCurrentPrice f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 57).take 9 = ["מוכר", "קא", "הדר", "ביה", "מקבל", "עליה", "מוכר", "מי", "שפרע"] ∧
     (words.drop 69).take 9 = ["לוקח", "קא", "הדר", "ביה", "מקבל", "עליה", "לוקח", "מי", "שפרע"]) ∧
    (curseFallsOnSeller true = true ∧ curseFallsOnSeller false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.DowryPriceFell
