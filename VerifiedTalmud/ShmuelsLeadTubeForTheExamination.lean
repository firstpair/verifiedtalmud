import VerifiedTalmud.Catalog
/-! 66a:8. First flag: the tube is of lead; second: its mouth is rolled inward. Any other tube may wound her, so blood found could come from the scratch. First flag: lead; second: its mouth rolled inward. Only a lead tube with an inward-rolled mouth makes the test valid. -/
namespace Talmud.ShmuelsLeadTubeForTheExamination
open Catalog

def words : List String := ["שפופרת", "אפגורי", "מפגרא", "לה", "אמר", "שמואל", "בשפופרת", "של", "אבר", "ופיה", "רצוף", "לתוכה"]

abbrev scrapes (lead rolledMouth : Bool) : Bool := !(lead && rolledMouth)
abbrev testValid (lead rolledMouth : Bool) : Bool := lead && rolledMouth

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 4 = ["שפופרת", "אפגורי", "מפגרא", "לה"]) ∧
    (scrapes true true = false ∧ scrapes false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (l : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 6 = ["בשפופרת", "של", "אבר", "ופיה", "רצוף", "לתוכה"]) ∧
    (testValid true true = true ∧ testValid l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ShmuelsLeadTubeForTheExamination
