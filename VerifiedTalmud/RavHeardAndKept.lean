import VerifiedTalmud.Catalog
/-! 170b:4–5. The flags record that the witnesses tore the old document and that the new one bears the first date. Rav Huna answers that Rav heard it and kept his view, so hearing alone does not settle it. -/
namespace Talmud.RavHeardAndKept
open Catalog

def paragraph4 : List String := ["אמר", "ליה", "רב", "נחמן", "לרב", "הונא", "ואמרי", "לה", "רב", "ירמיה", "בר", "אבא", "לרב", "הונא", "אי", "שמיעא", "ליה", "לרב", "הא", "[ברייתא]", "דתניא", "עדים", "מקרעין", "את", "השטר", "וכותבין", "לו", "שטר", "אחר", "מזמן", "ראשון", "הוה", "הדר", "ביה"]
def paragraph5 : List String := ["אמר", "ליה", "שמיע", "ליה", "ולא", "הדר", "ביה"]

def words : List String := paragraph4 ++ paragraph5
abbrev replacementValid (torn datedAsFirst : Bool) := torn && datedAsFirst
abbrev retracts (heard persuaded : Bool) := heard && persuaded

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «rav-huna» then decide ((words.drop 4).take 2 = ["לרב", "הונא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 8).take 4 = ["רב", "ירמיה", "בר", "אבא"]) else
  if p = «rav» then decide ((words.drop 16).take 3 = ["ליה", "לרב", "הא"]) else
  false

theorem textualCase (t d : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 21).take 10 = ["עדים", "מקרעין", "את", "השטר", "וכותבין", "לו", "שטר", "אחר", "מזמן", "ראשון"]) ∧
    (replacementValid t d = true ↔ t = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 36).take 5 = ["שמיע", "ליה", "ולא", "הדר", "ביה"]) ∧
    (retracts true p = false ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavHeardAndKept
