import VerifiedTalmud.Catalog
/-! 6a:4. Rav Yosef objects from Nehemiah; Abaye answers that a kingdom does not go back on its word, so the concern about a donor who retracts does not apply. Difficulty 100 stands for uprooting mountains. -/
namespace Talmud.KingdomDoesNotRetract
open Catalog

def words : List String := ["מתיב", "רב", "יוסף", "(נחמיה", "ב,", "ח)", "ואיגרת", "אל", "אסף", "שומר", "הפרדס", "אשר", "למלך", "וגו'", "אמר", "ליה", "אביי", "שאני", "מלכותא", "דלא", "הדרא", "ביה", "דאמר", "שמואל", "אי", "אמר", "מלכותא", "עקרנא", "טורי", "עקר", "טורי", "ולא", "הדר", "ביה:"]

abbrev retracts (isKingdom gave : Bool) := gave && !isKingdom
abbrev carriedOut (saidByKingdom : Bool) (difficulty : Nat) := saidByKingdom || difficulty == 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 16).take 1 = ["אביי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 2 = ["דאמר", "שמואל"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 5 = ["שאני", "מלכותא", "דלא", "הדרא", "ביה"]) ∧
    (retracts k true = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 24).take 9 = ["אי", "אמר", "מלכותא", "עקרנא", "טורי", "עקר", "טורי", "ולא", "הדר"]) ∧
    (carriedOut true 100 = true ∧ carriedOut false 100 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KingdomDoesNotRetract
