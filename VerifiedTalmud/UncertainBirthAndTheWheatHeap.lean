import VerifiedTalmud.Catalog
/-! 13a:5. Model the conditional vow under Rabbi Yehuda’s lenient treatment of uncertainty. Separate knowledge from the unknown fact. Hold the actual quantity fixed and let the condition be reaching the stipulated amount. -/
namespace Talmud.UncertainBirthAndTheWheatHeap
open Catalog

def words : List String := ["הפילה", "אשתו", "אינו", "נזיר:", "מאן", "קתני", "לה", "רבי", "יהודה", "דכרי", "הוא:"]

abbrev binds (known conditionMet : Bool) := known && conditionMet

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["הפילה", "אשתו", "אינו", "נזיר:"]) ∧
    (binds false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 7 = ["מאן", "קתני", "לה", "רבי", "יהודה", "דכרי", "הוא:"]) ∧
    (binds false c ≠ binds true c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UncertainBirthAndTheWheatHeap
