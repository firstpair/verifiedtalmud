import VerifiedTalmud.Catalog
/-! 23b:11. Compare a report of death with delivery of a document under the mishna’s rationale. The flag denotes credibility of the report on its own. Hold separate formal requirements fixed. Restrict the test to the case in which the court requires a declaration about both writing and signing. -/
namespace Talmud.TheWritingAndTheWifesOwnDeclaration
open Catalog

def words : List String := ["מה", "בין", "גט", "למיתה", "שהכתב", "מוכיח", "האשה", "עצמה", "מביאה", "את", "גיטה", "ובלבד", "שהיא", "צריכה", "לומר", "בפני", "נכתב", "ובפני", "נחתם:"]

abbrev supported1655 (spoken written : Bool) := spoken || written
abbrev declares1655 (writing signing : Bool) := writing && signing

theorem textualCase (s : Bool) :
    ((words.drop 0).take 6 = ["מה", "בין", "גט", "למיתה", "שהכתב", "מוכיח"]) ∧
    (supported1655 s false ≠ supported1655 s true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w s : Bool) :
    ((words.drop 6).take 5 = ["האשה", "עצמה", "מביאה", "את", "גיטה"] ∧
     (words.drop 15).take 4 = ["בפני", "נכתב", "ובפני", "נחתם:"]) ∧
    (declares1655 w s = true ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.TheWritingAndTheWifesOwnDeclaration
