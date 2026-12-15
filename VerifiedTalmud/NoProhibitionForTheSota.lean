import VerifiedTalmud.Catalog
/-! 11b:5–6. He holds none: a husband who returns to his sota wife transgresses no prohibition. The flags mark his view and a sota. “After she was defiled” speaks of a valid marriage, as “becomes” and “wife” are written there, not of a sota. The flags mark a context of marriage and a sota. -/
namespace Talmud.NoProhibitionForTheSota
open Catalog

def paragraph5 : List String := ["למיקם", "עלה", "בלאו", "ור'", "יוסי", "בן", "כיפר", "לאו", "בסוטה", "לית", "ליה", "ואפי'", "זנאי", "נמי"]
def paragraph6 : List String := ["מאי", "טעמא", "הויה", "ואישות", "כתיב", "בה"]

def words : List String := paragraph5 ++ paragraph6
abbrev hasProhibition (yoseView sota : Bool) : Bool := sota && !yoseView
abbrev verseApplies (marriageWritten sota : Bool) : Bool := marriageWritten

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-kippar» then decide ((words.drop 4).take 3 = ["יוסי", "בן", "כיפר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-kippar» = true ∧
     (words.drop 7).take 4 = ["לאו", "בסוטה", "לית", "ליה"]) ∧
    (hasProhibition true s = false ∧ hasProhibition false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-kippar» = true ∧
     (words.drop 16).take 4 = ["הויה", "ואישות", "כתיב", "בה"]) ∧
    (verseApplies true s = true ∧ verseApplies false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NoProhibitionForTheSota
