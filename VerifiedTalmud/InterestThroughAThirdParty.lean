import VerifiedTalmud.Catalog
/-! 71b:4–5. The first flag says the original borrower is a Jew and the lender a gentile, the second that the gentile presented the borrower to the new lender. Taking over a Jew’s debt at interest is forbidden. When a gentile borrowed from a Jew, another Jew may take it over, unless the gentile was presented to him. -/
namespace Talmud.InterestThroughAThirdParty
open Catalog

def paragraph4 : List String := ["מלוה", "ישראל", "מעותיו", "של", "נכרי", "מדעת", "הנכרי", "כו':", "תנו", "רבנן", "מלוה", "ישראל", "מעותיו", "של", "נכרי", "מדעת", "הנכרי", "אבל", "לא", "מדעת", "ישראל", "כיצד", "ישראל", "שלוה", "מעות", "מן", "הנכרי", "ברבית", "וביקש", "להחזירם", "לו", "מצאו", "ישראל", "אחר", "ואמר", "לו", "תנם", "לי", "ואני", "אעלה", "לך", "כדרך", "שאתה", "מעלה", "לו", "אסור", "ואם", "העמידו", "אצל", "נכרי", "מותר"]
def paragraph5 : List String := ["וכן", "נכרי", "שלוה", "מעות", "מישראל", "ברבית", "וביקש", "להחזירם", "לו", "מצאו", "ישראל", "אחר", "ואמר", "לו", "תנם", "לי", "ואני", "אעלה", "לך", "כדרך", "שאתה", "מעלה", "לו", "מותר", "ואם", "העמידו", "אצל", "ישראל", "אסור"]

def words : List String := paragraph4 ++ paragraph5
abbrev permitted (jewBorrowedFromGentile presented : Bool) : Bool := !jewBorrowedFromGentile && !presented

theorem textualCase  :
    ((words.drop 22).take 9 = ["ישראל", "שלוה", "מעות", "מן", "הנכרי", "ברבית", "וביקש", "להחזירם", "לו"]) ∧
    (permitted true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 75).take 5 = ["ואם", "העמידו", "אצל", "ישראל", "אסור"]) ∧
    (permitted a b = true ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.InterestThroughAThirdParty
