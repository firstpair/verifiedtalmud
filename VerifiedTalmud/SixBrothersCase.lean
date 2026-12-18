import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 28b:14–16. Cases that can arise and are not subject to dispute. The brother’s wife from before his birth arises here only on Rabbi Shimon’s view, so Abaye leaves it out. The names are the Gemara’s stock names for the brothers. Two die, two are born, two marry and die, and the sisters fall before the two born later. -/
namespace Talmud.SixBrothersCase
open Catalog

def paragraph14 : List String := ["ואביי", "מתרגם", "אף", "בתו", "(באה)", "מאנוסתו", "כיון", "דאשכוחי", "משכחת", "לה", "אי", "בעיא", "באונסין", "תיהוי", "אי", "בעיא", "בנשואין", "תהוי", "אבל", "אשת", "אחיו", "שלא", "היה", "בעולמו", "לא", "כיון", "דאליבא", "דר\"ש", "הוא", "דמשכחת", "לה", "אליבא", "דרבנן", "לא", "משכחת", "לה", "בפלוגתא", "לא", "קמיירי"]
def paragraph15 : List String := ["ורב", "ספרא", "מתרגם", "אף", "אשת", "אחיו", "שלא", "היה", "בעולמו", "ומשכחת", "לה", "בשיתא", "אחי", "ואליבא", "דר\"ש", "וסימניך", "מת", "נולד", "וייבם", "מת", "נולד", "וייבם"]
def paragraph16 : List String := ["ראובן", "ושמעון", "נשואין", "שתי", "אחיות", "לוי", "ויהודה", "נשואין", "שתי", "נכריות", "מת", "ראובן", "נולד", "יששכר", "וייבם", "לוי", "מת", "שמעון", "נולד", "זבולן", "וייבם", "יהודה", "מתו", "לוי", "ויהודה", "בלא", "בנים", "ונפלו", "להו", "קמי", "יששכר", "וזבולן"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev taught (caseCanArise disputed : Bool) := caseCanArise && !disputed
abbrev brothers : List String := ["ראובן", "שמעון", "לוי", "יהודה", "יששכר", "זבולן"]
abbrev survivors : List String := ["יששכר", "זבולן"]

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["ואביי", "מתרגם"]) else
  if p = «rav-safra» then decide ((words.drop 39).take 3 = ["ורב", "ספרא", "מתרגם"]) else
  false


def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((paragraph15.drop 13).take 2 = ["ואליבא", "דר\"ש"]) else
  false

theorem textualCase (d : Bool) :
    (participant «shimon-bar-yochai» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 10).take 8 = ["אי", "בעיא", "באונסין", "תיהוי", "אי", "בעיא", "בנשואין", "תהוי"] ∧
     (words.drop 36).take 3 = ["בפלוגתא", "לא", "קמיירי"]) ∧
    (taught true d = true ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (participant «shimon-bar-yochai» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rav-safra» = true ∧
     (words.drop 48).take 4 = ["ומשכחת", "לה", "בשיתא", "אחי"] ∧
     (words.drop 88).take 5 = ["ונפלו", "להו", "קמי", "יששכר", "וזבולן"]) ∧
    (brothers.length = 6 ∧ brothers.Nodup ∧
     brothers.filter (fun b => !["ראובן","שמעון","לוי","יהודה"].contains b) = survivors ∧
     survivors.length = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixBrothersCase
