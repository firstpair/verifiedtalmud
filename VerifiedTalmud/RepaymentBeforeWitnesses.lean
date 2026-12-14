import VerifiedTalmud.Catalog
/-! 38b:13. The flags record the creditor’s stipulation and a repayment made before witnesses. Only the claim of repayment is modeled. The debtor claims to have paid without witnesses. The stated reason makes the stipulation decisive. -/
namespace Talmud.RepaymentBeforeWitnesses
open Catalog

def words : List String := ["מנה", "לי", "בידך", "אמר", "לו", "הן", "אל", "תתנהו", "לי", "אלא", "בעדים", "למחר", "אמר", "לו", "תנהו", "לי", "נתתיו", "לך", "חייב", "מפני", "שצריך", "ליתנו", "בעדים"]

abbrev liable (stipulated witnessed : Bool) := stipulated && !witnessed

theorem textualCase (s : Bool) :
    ((words.drop 6).take 5 = ["אל", "תתנהו", "לי", "אלא", "בעדים"]) ∧
    (liable s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s w : Bool) :
    ((words.drop 16).take 7 = ["נתתיו", "לך", "חייב", "מפני", "שצריך", "ליתנו", "בעדים"]) ∧
    (liable s w = true ↔ s = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.RepaymentBeforeWitnesses
