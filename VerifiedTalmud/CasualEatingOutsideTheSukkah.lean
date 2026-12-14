import VerifiedTalmud.Catalog
/-! 26a:10. The figures are numbers of eggs. The flag is whether that amount is often a person’s whole meal. -/
namespace Talmud.CasualEatingOutsideTheSukkah
open Catalog

def words : List String := ["אוכלים", "אכילת", "עראי", "חוץ", "לסוכה", "וכמה", "אכילת", "עראי", "אמר", "רב", "יוסף", "תרתי", "או", "תלת", "ביעי", "א\"ל", "אביי", "והא", "זימנין", "סגיאין", "סגי", "ליה", "לאיניש", "בהכי", "והוה", "ליה", "סעודת", "קבע", "אלא", "אמר", "אביי", "כדטעים", "בר", "בי", "רב", "ועייל", "לכלה"]

abbrev casual (sometimesAFullMeal : Bool) := !sometimesAFullMeal

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 8).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((words.drop 16).take 1 = ["אביי"]) else
  false

theorem textualCase (lo hi : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 4 = ["תרתי", "או", "תלת", "ביעי"]) ∧
    (lo = 2 → hi = 3 → hi - lo = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 4 = ["והוה", "ליה", "סעודת", "קבע"]) ∧
    (casual s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CasualEatingOutsideTheSukkah
