import VerifiedTalmud.Catalog
/-! 22b:11–13. Measure the borrowed minimum in silver shekels. With the passages joined, only an independent exclusion from the verbal analogy blocks the inference about uncertain misuse. -/
namespace Talmud.CommandmentsExcludingOneDirectionOfComparison
open Catalog

def paragraph11 : List String := ["ורבנן", "סברי", "תחתון", "הוא", "דגמר", "מעליון", "לאשם", "בכסף", "שקלים"]
def paragraph12 : List String := ["ור\"ע", "סבר", "אין", "היקש", "למחצה", "מכלל", "דרבנן", "סברי", "יש", "היקש", "למחצה", "והא", "קיימא", "לן", "דאין", "היקש", "למחצה"]
def paragraph13 : List String := ["דכולי", "עלמא", "אין", "היקש", "למחצה", "והכא", "ה\"ט", "דרבנן", "דגמירי", "מצות", "מצות", "אפקיה", "מהקישא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev priceOK (silver : Nat) := 2 ≤ silver
abbrev inferMisuse (joined excluded : Bool) := joined && !excluded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 9).take 1 = ["ור\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 7 = ["תחתון", "הוא", "דגמר", "מעליון", "לאשם", "בכסף", "שקלים"]) ∧
    (¬ priceOK 1 ∧ priceOK 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 5 = ["ור\"ע", "סבר", "אין", "היקש", "למחצה"] ∧
     (words.drop 26).take 5 = ["דכולי", "עלמא", "אין", "היקש", "למחצה"] ∧
     (words.drop 35).take 4 = ["מצות", "מצות", "אפקיה", "מהקישא"]) ∧
    (inferMisuse true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.CommandmentsExcludingOneDirectionOfComparison
