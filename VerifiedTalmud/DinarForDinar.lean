import VerifiedTalmud.Catalog
/-! 45a:1–3. Forbidden. Produce. -/
namespace Talmud.DinarForDinar
open Catalog

def paragraph1 : List String := ["אסור", "ללוות", "דינר", "בדינר"]
def paragraph2 : List String := ["דינר", "דמאי", "אילימא", "דינר", "של", "כסף", "בדינר", "של", "כסף", "לגבי", "נפשיה", "מי", "איכא", "למ\"ד", "לאו", "טבעא", "הוי", "אלא", "פשיטא", "דינר", "של", "זהב", "בדינר", "של", "זהב", "ולמאן", "אי", "לב\"ה", "הא", "אמרי", "טבעא", "הוי", "אלא", "לאו", "לב\"ש", "וש\"מ", "ר'", "יוחנן", "הוא", "דאמר", "אין", "מחללינן"]
def paragraph3 : List String := ["לא", "לעולם", "אימא", "לך", "ר'", "יוחנן", "הוא", "דאמר", "מחללינן", "ושאני", "הלואה", "כיון", "דלענין", "מקח", "וממכר", "שויוהו", "רבנן", "כי", "פירא", "דאמרינן", "איהו", "ניהו", "דאוקיר", "וזיל", "לגבי", "הלואה", "נמי", "פירא", "הוי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev forbidden5229 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 40).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["אסור", "ללוות", "דינר", "בדינר"]) ∧
    (forbidden5229 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 70).take 5 = ["לגבי", "הלואה", "נמי", "פירא", "הוי"]) ∧
    (forbidden5229 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DinarForDinar
