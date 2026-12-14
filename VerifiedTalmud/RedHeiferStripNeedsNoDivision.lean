import VerifiedTalmud.Catalog
/-! 41b:17. The flags mark that the rite is the leper’s and that it is the red heifer’s. The leper’s strip is divided; the heifer’s is not. The flags mark that the mishna is read “the tail of the strip” and that it is read “the remnant of the strip”. The answer reads tail, not remnant, so no division is implied. -/
namespace Talmud.RedHeiferStripNeedsNoDivision
open Catalog

def words : List String := ["ודפרה", "לא", "בעי", "חלוקה", "איתיביה", "אביי", "כיצד", "הוא", "עושה", "כורכן", "בשירי", "לשון", "אימא", "בזנב", "לשון"]

abbrev requiresSplit (leper heifer : Bool) : Bool := leper && !heifer
abbrev wrapsInTail (readTail readRemnant : Bool) : Bool := readTail && !readRemnant

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 4).take 2 = ["איתיביה", "אביי"]) else
  false

theorem textualCase (l h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["ודפרה", "לא", "בעי", "חלוקה"]) ∧
    (requiresSplit l h = true ↔ l = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases h <;> decide

theorem consequence (t r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 12).take 3 = ["אימא", "בזנב", "לשון"]) ∧
    (wrapsInTail t r = true ↔ t = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

end Talmud.RedHeiferStripNeedsNoDivision
