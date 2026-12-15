import VerifiedTalmud.Catalog
/-! 49a:5–7. Evaluate each alley separately according to habitual use. Assume no other impediment. Hold the courtyard’s customary use fixed. The alternative is joining the other alley in Rabba bar Rav Huna’s case. -/
namespace Talmud.TheCourtyardsUnaccustomedAlley
open Catalog

def paragraph5 : List String := ["לא", "עירבה", "עם", "שניהם", "אוסרת", "על", "שניהן"]
def paragraph6 : List String := ["היתה", "באחד", "רגילה", "ובאחד", "אינה", "רגילה", "זה", "שרגילה", "בו", "אסור", "וזה", "שאינה", "רגילה", "בו", "מותר"]
def paragraph7 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "עירבה", "עם", "שאינה", "רגילה", "בו", "הותר", "רגילה", "לעצמו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev bars (used alternateJoined : Bool) := used && !alternateJoined

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 22).take 5 = ["אמר", "רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 0).take 7 = ["לא", "עירבה", "עם", "שניהם", "אוסרת", "על", "שניהן"] ∧
     (words.drop 13).take 9 = ["זה", "שרגילה", "בו", "אסור", "וזה", "שאינה", "רגילה", "בו", "מותר"]) ∧
    (bars u false = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 27).take 8 = ["עירבה", "עם", "שאינה", "רגילה", "בו", "הותר", "רגילה", "לעצמו"]) ∧
    (bars true a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheCourtyardsUnaccustomedAlley
