import VerifiedTalmud.Catalog
/-! 53a:8–9. Compare only damage to the water and the following case of a fall caused by digging noise. Assume the other conditions of each case. Under the supporting teaching for Rav, backward motion separates the two outcomes. -/
namespace Talmud.JosephPitWaterDirection
open Catalog

def paragraph8 : List String := ["רב", "יוסף", "אמר", "הכא", "בנזקי.", "בור", "בשור", "עסקינן", "מאי", "ניהו", "שהבאיש", "את", "מימיו", "דלא", "שנא", "לפניו", "ולא", "שנא", "לאחריו", "מיחייב"]
def paragraph9 : List String := ["תני", "רב", "חנניה", "לסיועי", "לרב", "ונפל", "עד", "שיפול", "דרך", "נפילה", "מכאן", "אמרו", "נפל", "לפניו", "מקול", "הכרייה", "חייב", "לאחריו", "מקול", "הכרייה", "פטור", "וזה", "וזה", "בבור"]

def words : List String := paragraph8 ++ paragraph9
abbrev relevant (water forward : Bool) := water || forward

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 1 = ["יוסף"]) else
  if p = «rav» then decide ((words.drop 24).take 1 = ["לרב"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 3 = ["רב", "יוסף", "אמר"] ∧
     (words.drop 10).take 10 = ["שהבאיש", "את", "מימיו", "דלא", "שנא", "לפניו", "ולא", "שנא", "לאחריו", "מיחייב"]) ∧
    (relevant true a = relevant true b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 2 = ["לסיועי", "לרב"] ∧
     (words.drop 32).take 9 = ["נפל", "לפניו", "מקול", "הכרייה", "חייב", "לאחריו", "מקול", "הכרייה", "פטור"]) ∧
    (relevant true f ≠ relevant false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.JosephPitWaterDirection
