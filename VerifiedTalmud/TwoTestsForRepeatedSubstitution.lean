import VerifiedTalmud.Catalog
/-! 9b:5–6. Rabbi Avin tests Rabbi Yoḥanan’s reading. A replacement animal carries the same sanctity, so only continuity of sanctity flags repetition. The animal remains the same but its designation changes to a burnt offering. The paired dilemmas leave the governing criterion open. -/
namespace Talmud.TwoTestsForRepeatedSubstitution
open Catalog

def paragraph5 : List String := ["לישנא", "אחרינא", "בעי", "ר'", "אבין", "לרבי", "יוחנן", "דאמר", "אין", "ממירין", "וחוזרין", "וממירין", "הפריש", "אשם", "להתכפר", "בו", "והמיר", "בו", "והומם", "וחללו", "על", "אחר", "מהו", "שיחזור", "וימיר"]
def paragraph6 : List String := ["נתכפר", "באשם", "אחר", "וניתק", "זה", "לעולה", "מהו", "שיחזיר", "וימיר"]

def words : List String := paragraph5 ++ paragraph6
abbrev repeated283 (byAnimal sameAnimal sameSanctity : Bool) := if byAnimal then sameAnimal else sameSanctity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 3).take 2 = ["ר'", "אבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 10 = ["בעי", "ר'", "אבין", "לרבי", "יוחנן", "דאמר", "אין", "ממירין", "וחוזרין", "וממירין"] ∧
     (words.drop 18).take 7 = ["והומם", "וחללו", "על", "אחר", "מהו", "שיחזור", "וימיר"]) ∧
    (repeated283 b false true = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 9 = ["נתכפר", "באשם", "אחר", "וניתק", "זה", "לעולה", "מהו", "שיחזיר", "וימיר"]) ∧
    (repeated283 b true false = !(repeated283 b false true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoTestsForRepeatedSubstitution
