import VerifiedTalmud.Catalog
/-! 88a:4–5. In the proposed reading the creditor’s children face a new burden even against the original borrower. The revised clause avoids that consequence. Model only this particular oath. The creditor’s heirs claim against the debtor’s heirs. Comparing with an unrestricted rule for creditor heirs isolates the excluded case of the living borrower. -/
namespace Talmud.WhichOrphansMustSwear
open Catalog

def paragraph4 : List String := ["מנכסים", "משועבדים:", "תנן", "התם", "וכן", "היתומים", "לא", "יפרעו", "אלא", "בשבועה"]
def paragraph5 : List String := ["ממאן", "אילימא", "מלוה", "השתא", "אביהן", "שקיל", "בלא", "שבועה", "ואינהו", "בשבועה", "אלא", "ה\"ק", "וכן", "היתומים", "מן", "היתומים", "לא", "יפרעו", "אלא", "בשבועה"]

def words : List String := paragraph4 ++ paragraph5
abbrev oath173 (creditorHeirs debtorHeirs : Bool) := creditorHeirs && debtorHeirs

theorem textualCase (c : Bool) :
    ((words.drop 4).take 6 = ["וכן", "היתומים", "לא", "יפרעו", "אלא", "בשבועה"] ∧
     (words.drop 10).take 10 = ["ממאן", "אילימא", "מלוה", "השתא", "אביהן", "שקיל", "בלא", "שבועה", "ואינהו", "בשבועה"]) ∧
    (oath173 c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c d : Bool) :
    ((words.drop 22).take 8 = ["וכן", "היתומים", "מן", "היתומים", "לא", "יפרעו", "אלא", "בשבועה"]) ∧
    (oath173 c d ≠ c ↔ c = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.WhichOrphansMustSwear
