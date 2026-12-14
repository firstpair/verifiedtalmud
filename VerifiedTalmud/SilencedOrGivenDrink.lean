import VerifiedTalmud.Catalog
/-! 104b:7. The flags mark the two similar words, one meaning that Rav silenced them and the other that he gave them to drink. The question treats them as alternatives. Rav Huna confirms the first word. The model then leaves no room for the second. -/
namespace Talmud.SilencedOrGivenDrink
open Catalog

def words : List String := ["אמר", "ליה", "רבי", "אבא", "לרב", "הונא", "אמר", "רב", "הכי", "אמר", "ליה", "אישתיקן", "קאמרת", "או", "אשקיין", "קאמרת", "אמר", "ליה", "אישתיקן", "קאמינא:"]

abbrev answer (silence drink : Bool) := silence && !drink

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 3).take 1 = ["אבא"]) else
  if p = «rav-huna» then decide ((words.drop 5).take 1 = ["הונא"]) else
  if p = «rav» then decide ((words.drop 6).take 3 = ["אמר", "רב", "הכי"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 5 = ["אישתיקן", "קאמרת", "או", "אשקיין", "קאמרת"]) ∧
    (answer s d = true ↔ s = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 2 = ["אישתיקן", "קאמינא:"]) ∧
    (answer true d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SilencedOrGivenDrink
