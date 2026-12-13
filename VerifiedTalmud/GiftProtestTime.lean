import VerifiedTalmud.Catalog
/-! 39b:14. Only the two cases where a gift is made directly and the recipient protests. The attribution is alternative. -/
namespace Talmud.GiftProtestTime
open Catalog

def words : List String := ["אמר", "רבה", "ואיתימא", "רבי", "יוחנן", "בצווח", "מעיקרא", "דכ\"ע", "לא", "פליגי", "דלא", "קנה", "בשותק", "ובסוף", "צווח", "דכ\"ע", "לא", "פליגי", "דקנה"]

def named (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רבי", "יוחנן"]) else
  false
def acquired (immediate : Bool) := !immediate

theorem consensus :
    named «rabbah-b-nachmani» = true ∧
    named «rabbi-yochanan-b-napacha» = true ∧
    (words.drop 2).take 3 = ["ואיתימא", "רבי", "יוחנן"] ∧
    (words.drop 5).take 2 = ["בצווח", "מעיקרא"] ∧
    (words.drop 12).take 3 = ["בשותק", "ובסוף", "צווח"] ∧
    (acquired true = false ∧ acquired false = true) := by
  decide

theorem timing (a b : Bool) :
    named «rabbah-b-nachmani» = true ∧
    named «rabbi-yochanan-b-napacha» = true ∧
    (words.drop 10).take 2 = ["דלא", "קנה"] ∧
    (words.drop 18).take 1 = ["דקנה"] ∧
    (acquired a ≠ acquired b ↔ a ≠ b) := by
  cases a <;> cases b <;> decide

end Talmud.GiftProtestTime
