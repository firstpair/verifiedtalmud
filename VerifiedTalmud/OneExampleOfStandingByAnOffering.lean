import VerifiedTalmud.Catalog
/-! 8a:3. Present means standing as close as permitted in the aligned explanation. Model the proposed condition alone. The two further classes are omitted from the original example but satisfy the same presence test. -/
namespace Talmud.OneExampleOfStandingByAnOffering
open Catalog

def words : List String := ["אילימא", "משום", "דאתיין", "וקיימין", "אקורבנייהו", "דתניא", "אין", "קרבנו", "של", "אדם", "קרב", "אלא", "אם", "כן", "עומד", "על", "גביו", "אי", "הכי", "זבין", "וזבות", "נמי", "אה\"נ", "ותנא", "חדא", "מינייהו", "נקט"]

inductive Case where | childbirth | zav | zava deriving DecidableEq
abbrev mentioned (c : Case) := c = .childbirth
abbrev admissible (_c : Case) (present : Bool) := present

theorem textualCase (c : Case) :
    ((words.drop 6).take 11 = ["אין", "קרבנו", "של", "אדם", "קרב", "אלא", "אם", "כן", "עומד", "על", "גביו"]) ∧
    (admissible c false = false) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (p : Bool) :
    ((words.drop 17).take 10 = ["אי", "הכי", "זבין", "וזבות", "נמי", "אה\"נ", "ותנא", "חדא", "מינייהו", "נקט"]) ∧
    ((¬ mentioned .zav ∧ ¬ mentioned .zava) ∧ admissible .zav p = admissible .childbirth p ∧ admissible .zava p = admissible .childbirth p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.OneExampleOfStandingByAnOffering
