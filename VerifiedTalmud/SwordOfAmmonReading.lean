import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 43a:11–12. The first flag records that the verse singles out this killing. The second marks the victim as a rebel against the king. The rebellion is found in his calling Joab “my lord” before the king. -/
namespace Talmud.SwordOfAmmonReading
open Catalog

def paragraph11 : List String := ["ואיבעית", "אימא", "שאני", "התם", "דגלי", "רחמנא", "אותו", "הרגת", "בחרב", "בני", "עמון"]
def paragraph12 : List String := ["ואידך", "הרי", "לך", "כחרב", "בני", "עמון", "מה", "חרב", "בני", "עמון", "אין", "אתה", "נענש", "עליו", "אף", "אוריה", "החתי", "אי", "אתה", "נענש", "עליו", "מאי", "טעמא", "מורד", "במלכות", "הוה", "דקאמר", "ליה", "(שמואל", "ב", "יא,", "יא)", "ואדוני", "יואב", "וכל", "עבדי", "אדוני", "על", "פני", "השדה", "חונים"]

def words : List String := paragraph11 ++ paragraph12
abbrev punished (verseReveals rebel : Bool) := verseReveals && !rebel

def inPassage (p : Person) : Bool :=
  if p = «uriah-the-hittite» then decide ((words.drop 26).take 2 = ["אוריה", "החתי"]) else
  if p = «yoav» then decide ((words.drop 44).take 1 = ["יואב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «king-david» then decide ((paragraph12.drop 10).take 4 = ["אין", "אתה", "נענש", "עליו"]) else
  false

theorem textualCase (v : Bool) :
    (participant «king-david» = true) ∧
    ((inPassage «uriah-the-hittite» = true ∧
     inPassage «yoav» = true ∧
     (words.drop 6).take 5 = ["אותו", "הרגת", "בחרב", "בני", "עמון"]) ∧
    (punished v false = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (participant «king-david» = true) ∧
    ((inPassage «uriah-the-hittite» = true ∧
     inPassage «yoav» = true ∧
     (words.drop 17).take 15 = ["מה", "חרב", "בני", "עמון", "אין", "אתה", "נענש", "עליו", "אף", "אוריה", "החתי", "אי", "אתה", "נענש", "עליו"] ∧
     (words.drop 34).take 3 = ["מורד", "במלכות", "הוה"]) ∧
    (punished v true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SwordOfAmmonReading
