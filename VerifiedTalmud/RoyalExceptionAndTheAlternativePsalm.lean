import VerifiedTalmud.Catalog
/-! 12b:8. Samuel identifies the book. Treat royal status as a possible exception to the inference, without deciding it. Model the Psalm as independent of the special claim of a king upon his subjects. -/
namespace Talmud.RoyalExceptionAndTheAlternativePsalm
open Catalog

def words : List String := ["מ\"ט", "אילימא", "משום", "דכתיב", "(שמואל", "א", "כב,", "ח)", "ואין", "חולה", "מכם", "עלי", "(ואין)", "[ו]", "גולה", "את", "אזני", "דילמא", "מלך", "שאני", "אלא", "מהכא", "(תהלים", "לה,", "יג)", "ואני", "בחלותם", "לבושי", "וגו':"]

abbrev firstBook := «samuel-(prophet)»
abbrev usable (royalSource exceptional : Bool) := !(royalSource && exceptional)

def inPassage (p : Person) : Bool :=
  if p = «samuel-(prophet)» then decide ((words.drop 4).take 1 = ["(שמואל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «samuel-(prophet)» = true ∧
     (words.drop 1).take 7 = ["אילימא", "משום", "דכתיב", "(שמואל", "א", "כב,", "ח)"] ∧
     (words.drop 17).take 3 = ["דילמא", "מלך", "שאני"]) ∧
    (firstBook = «samuel-(prophet)» ∧ (usable true e = false ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «samuel-(prophet)» = true ∧
     (words.drop 17).take 12 = ["דילמא", "מלך", "שאני", "אלא", "מהכא", "(תהלים", "לה,", "יג)", "ואני", "בחלותם", "לבושי", "וגו':"]) ∧
    (usable false e ≠ usable true e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RoyalExceptionAndTheAlternativePsalm
