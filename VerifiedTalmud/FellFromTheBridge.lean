import VerifiedTalmud.Catalog
/-! 31b:22. For Rabbi Natan, who needs no intent, she fell from a bridge into the river. The flags mark Rabbi Natan’s view and some intent to enter the water. For the Rabbis, who need intent, she went down to cool off: intent to enter the water, without thought of purity. -/
namespace Talmud.FellFromTheBridge
open Catalog

def words : List String := ["א\"ר", "פפא", "לר'", "נתן", "שנפלה", "מן", "הגשר", "ולרבנן", "שירדה", "להקר:"]

abbrev validImmersion (natanView someIntent : Bool) : Bool := natanView || someIntent

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 1 = ["פפא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 3).take 2 = ["נתן", "שנפלה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 2).take 5 = ["לר'", "נתן", "שנפלה", "מן", "הגשר"]) ∧
    (validImmersion true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 7).take 3 = ["ולרבנן", "שירדה", "להקר:"]) ∧
    (validImmersion n true = true ∧ validImmersion false false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FellFromTheBridge
