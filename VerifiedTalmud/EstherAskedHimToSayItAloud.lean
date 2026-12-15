import VerifiedTalmud.Catalog
/-! 16b:13–14. The first flag says the king was speaking, the second that an angel struck him on the mouth. An angel came and struck him, so his speech was cut off. The first flag says the decree is in a letter, the second that Esther asked. She asked him to say aloud what was written in the letter. -/
namespace Talmud.EstherAskedHimToSayItAloud
open Catalog

def paragraph13 : List String := ["ויאמר", "המלך", "לאסתר", "המלכה", "בשושן", "הבירה", "הרגו", "היהודים", "אמר", "רבי", "אבהו", "מלמד", "שבא", "מלאך", "וסטרו", "על", "פיו"]
def paragraph14 : List String := ["ובבאה", "לפני", "המלך", "אמר", "עם", "הספר", "אמר", "אמרה", "מיבעי", "ליה", "אמר", "רבי", "יוחנן", "אמרה", "לו", "יאמר", "בפה", "מה", "שכתוב", "בספר"]

def words : List String := paragraph13 ++ paragraph14
abbrev cutOff (speaking angelStruck : Bool) : Bool := speaking && angelStruck
abbrev saidOrally (inLetter estherAsked : Bool) : Bool := inLetter && estherAsked

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 8).take 3 = ["אמר", "רבי", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «esther» then decide ((words.drop 2).take 1 = ["לאסתר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «esther» = true ∧
     (words.drop 12).take 5 = ["שבא", "מלאך", "וסטרו", "על", "פיו"]) ∧
    (cutOff s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «esther» = true ∧
     (words.drop 32).take 5 = ["יאמר", "בפה", "מה", "שכתוב", "בספר"]) ∧
    (saidOrally true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.EstherAskedHimToSayItAloud
