import VerifiedTalmud.Catalog
/-! 33a:1. False testimony disqualifying a priest on lineage grounds carries no monetary award in the cited example. The predicate only marks the absence of this payment obstacle. Measure compensation in whole perutot. The example falls below one peruta and therefore has no payable unit. -/
namespace Talmud.CasesWhereNoPaymentDisplacesTheRule
open Catalog

def words : List String := ["חובל", "בחבירו", "נמי", "א\"כ", "בטלת", "(דברים", "כה,", "ג)", "לא", "יוסיף", "פן", "יוסיף", "עדים", "זוממין", "נמי", "א\"כ", "בטלת", "(דברים", "כה,", "ב)", "והיה", "אם", "בן", "הכות", "הרשע", "אלא", "עדים", "זוממין", "אפשר", "לקיומה", "בבן", "גרושה", "ובן", "חלוצה", "חובל", "בחבירו", "נמי", "איכא", "לקיומה", "כגון", "שהכהו", "הכאה", "שאין", "בה", "שוה", "פרוטה"]

abbrev monetary643 (value : Nat) := 1 ≤ value
abbrev survives643 (lineage : Bool) (value : Nat) := lineage = true ∨ ¬ monetary643 value

theorem textualCase  :
    ((words.drop 25).take 9 = ["אלא", "עדים", "זוממין", "אפשר", "לקיומה", "בבן", "גרושה", "ובן", "חלוצה"]) ∧
    (survives643 true 0 ∧ ¬ monetary643 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 34).take 12 = ["חובל", "בחבירו", "נמי", "איכא", "לקיומה", "כגון", "שהכהו", "הכאה", "שאין", "בה", "שוה", "פרוטה"]) ∧
    (survives643 false n ↔ n < 1) := by
  refine ⟨by decide, ?_⟩
  simp [survives643,monetary643] <;> omega

end Talmud.CasesWhereNoPaymentDisplacesTheRule
