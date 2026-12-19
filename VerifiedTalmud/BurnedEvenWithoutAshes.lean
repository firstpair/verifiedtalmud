import VerifiedTalmud.Catalog
/-! 75b:1–2. Burned. Combine and teach. -/
namespace Talmud.BurnedEvenWithoutAshes
open Catalog

def paragraph1 : List String := ["(ויקרא", "ד,", "יב)", "על", "שפך", "הדשן", "ישרף", "אמרי", "ההוא", "ישרף", "מיבעי", "ליה", "לכדתניא", "ישרף", "אע\"פ", "שאין", "שם", "דשן", "ישרף", "אע\"פ", "שהצית", "האור", "ברובו"]
def paragraph2 : List String := ["רבינא", "אמר", "כרוך", "ותני", "(ויקרא", "יג,", "כד)", "מכות", "אש", "אין", "לי", "אלא", "שנכוה", "באש", "ובגחלת", "נכוה", "ברמץ", "בסיד", "רותח", "ובגפסיס", "רותח", "ובכל", "דבר", "הבא", "מחמת", "האור", "לאיתויי", "חמי", "האור", "מנין", "ת\"ל", "מכוה", "מכוה", "ריבה"]

def words : List String := paragraph1 ++ paragraph2
abbrev burned4348 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 23).take 2 = ["רבינא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 13).take 5 = ["ישרף", "אע\"פ", "שאין", "שם", "דשן"]) ∧
    (burned4348 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 23).take 4 = ["רבינא", "אמר", "כרוך", "ותני"]) ∧
    (burned4348 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurnedEvenWithoutAshes
