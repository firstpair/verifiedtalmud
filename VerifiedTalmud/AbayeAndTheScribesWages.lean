import VerifiedTalmud.Catalog
/-! 13a:8. Restrict the comparison to promissory notes on the intermediate days. Use the inference that the writer needs wages for food. -/
namespace Talmud.AbayeAndTheScribesWages
open Catalog

def words : List String := ["איתיביה", "אביי", "אין", "כותבין", "שטרי", "חוב", "במועד", "ואם", "אינו", "מאמינו", "או", "שאין", "לו", "מה", "יאכל", "ה\"ז", "יכתוב", "שאין", "לו", "מה", "יאכל", "לאתויי", "מאי", "לאו", "לאתויי", "שכר", "פעולה", "שמע", "מינה"]

abbrev mayWrite (distrust need : Bool) := distrust || need
abbrev objector := «abaye»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (d n : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 7 = ["איתיביה", "אביי", "אין", "כותבין", "שטרי", "חוב", "במועד"] ∧
     (words.drop 7).take 10 = ["ואם", "אינו", "מאמינו", "או", "שאין", "לו", "מה", "יאכל", "ה\"ז", "יכתוב"]) ∧
    (objector = «abaye» ∧ (mayWrite d n = false ↔ d = false ∧ n = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

theorem consequence (d : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 12 = ["שאין", "לו", "מה", "יאכל", "לאתויי", "מאי", "לאו", "לאתויי", "שכר", "פעולה", "שמע", "מינה"]) ∧
    (mayWrite d true ≠ mayWrite d false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AbayeAndTheScribesWages
