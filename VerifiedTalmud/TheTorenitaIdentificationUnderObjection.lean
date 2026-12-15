import VerifiedTalmud.Catalog
/-! 14a:1. If the named item is listed and the proposed equivalent is outside Sabbatical rules, identity conflicts with preservation of that status. Condition on the listing and on identity. The question challenges the required status of the proposed equivalent. -/
namespace Talmud.TheTorenitaIdentificationUnderObjection
open Catalog

def words : List String := ["גמ׳", "מאי", "איצטרובלין", "תורניתא", "ורמינהו", "הוסיפו", "עליהן", "אלכסין", "ואיצטרובלין", "מוכססין", "ובנות", "שוח", "ואי", "סלקא", "דעתך", "איצטרובלין", "תורניתא", "תורניתא", "מי", "איתא", "בשביעית"]

abbrev consistent72 (same namedListed proposedListed : Bool) := same = true → namedListed = proposedListed

theorem textualCase  :
    ((words.drop 1).take 3 = ["מאי", "איצטרובלין", "תורניתא"] ∧
     (words.drop 5).take 4 = ["הוסיפו", "עליהן", "אלכסין", "ואיצטרובלין"] ∧
     (words.drop 17).take 4 = ["תורניתא", "מי", "איתא", "בשביעית"]) ∧
    (¬ consistent72 true true false ∧ consistent72 false true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 12).take 5 = ["ואי", "סלקא", "דעתך", "איצטרובלין", "תורניתא"] ∧
     (words.drop 17).take 4 = ["תורניתא", "מי", "איתא", "בשביעית"]) ∧
    (consistent72 true true t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheTorenitaIdentificationUnderObjection
