import VerifiedTalmud.Catalog
/-! 27b:16. Assume Rava’s conditional premise and a system in which this route requires adequate identifying marks. This does not decide the Torah status of the rule. Compare the available evidence now and later. Equal treatment need not mean identical evidence. -/
namespace Talmud.RavasReciprocityForDistinguishingMarks
open Catalog

def words : List String := ["אמר", "רבא", "את\"ל", "סימנין", "לאו", "דאורייתא", "היכי", "מהדרינן", "אבידתא", "בסימנין", "דניחא", "ליה", "למוצא", "אבידה", "דנהדר", "בסימנין", "כי", "היכי", "דכי", "אבדה", "ליה", "לדידיה", "נמי", "נהדרו", "ליה", "בסימנין"]

abbrev speaker := «rava»
abbrev returns (policy marks : Bool) := policy && marks

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["אמר", "רבא", "את\"ל", "סימנין", "לאו", "דאורייתא"] ∧
     (words.drop 10).take 6 = ["דניחא", "ליה", "למוצא", "אבידה", "דנהדר", "בסימנין"]) ∧
    (speaker = «rava» ∧ (returns true m ≠ returns false m ↔ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 10 = ["כי", "היכי", "דכי", "אבדה", "ליה", "לדידיה", "נמי", "נהדרו", "ליה", "בסימנין"]) ∧
    (returns p a ≠ returns p b ↔ p = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> cases b <;> decide

end Talmud.RavasReciprocityForDistinguishingMarks
