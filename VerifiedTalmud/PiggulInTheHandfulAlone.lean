import VerifiedTalmud.Catalog
/-! 16a:1–2. The flags record Rabbi Meir’s view, an intention in every permitting act, and an offering whose handful alone permits it. Rabbi Meir imposes karet; the Rabbis require the intention in all that permits. In the meal offering of a sinner and the meal offering of jealousy, which have no frankincense, the handful alone permits, so intention in it brings karet. -/
namespace Talmud.PiggulInTheHandfulAlone
open Catalog

def paragraph1 : List String := ["מתני׳", "פיגל", "בקומץ", "ולא", "בלבונה", "בלבונה", "ולא", "בקומץ", "ר'", "מאיר", "אומר", "פיגול", "וחייבין", "עליו", "כרת", "וחכמים", "אומרים", "אין", "בו", "כרת", "עד", "שיפגל", "בכל", "המתיר"]
def paragraph2 : List String := ["ומודים", "חכמים", "לר'", "מאיר", "במנחת", "חוטא", "ובמנחת", "קנאות", "שאם", "פיגל", "בקומץ", "שהוא", "פיגול", "וחייבין", "עליו", "כרת", "שהקומץ", "הוא", "המתיר"]

def words : List String := paragraph1 ++ paragraph2
abbrev karet (meirView inBoth handfulSoleMatir : Bool) := meirView || inBoth || handfulSoleMatir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 3 = ["מאיר", "אומר", "פיגול"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 4 = ["פיגל", "בקומץ", "ולא", "בלבונה"]) ∧
    (karet false false false = false ∧ karet true b false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 28).take 4 = ["במנחת", "חוטא", "ובמנחת", "קנאות"]) ∧
    (karet false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiggulInTheHandfulAlone
