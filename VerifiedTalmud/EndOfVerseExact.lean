import VerifiedTalmud.Catalog
/-! 12b:13. The flag records that a transmitted answer on the measure has arrived. The measure itself is not modelled. Rav Dimi brings the answer when he comes. -/
namespace Talmud.EndOfVerseExact
open Catalog

def words : List String := ["ורבנן", "עד", "כמה", "כי", "אתא", "רב", "דימי", "אמר", "ר\"ל", "אמר", "ר\"ש", "בר", "אבא"]

abbrev answered (reportArrived : Bool) := reportArrived

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 6).take 1 = ["דימי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 0).take 3 = ["ורבנן", "עד", "כמה"]) ∧
    (answered false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 3).take 5 = ["כי", "אתא", "רב", "דימי", "אמר"]) ∧
    (answered r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.EndOfVerseExact
