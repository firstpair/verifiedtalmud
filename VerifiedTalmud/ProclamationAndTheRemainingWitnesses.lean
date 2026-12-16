import VerifiedTalmud.Catalog
/-! 89a:6. Separate the instigator, rebellious son, rebellious elder and conspiring witnesses by the lengths of their descriptions. The remaining ones are singled out in the witness passage because eligibility to testify is restricted. -/
namespace Talmud.ProclamationAndTheRemainingWitnesses
open Catalog

def words : List String := ["ת\"ר", "ארבעה", "צריכין", "הכרזה", "המסית", "ובן", "סורר", "ומורה", "וזקן", "ממרא", "ועדים", "זוממין", "בכולהו", "כתיב", "בהו", "וכל", "העם", "וכל", "ישראל", "בעדים", "זוממין", "כתיב", "והנשארי'", "דלא", "כולי", "עלמא", "חזו", "לסהדותא:"]

abbrev classes137 := (words.drop 4).take 8
abbrev audience137 := words.drop 19

theorem textualCase  :
    ((words.drop 1).take 3 = ["ארבעה", "צריכין", "הכרזה"] ∧
     (words.drop 4).take 8 = ["המסית", "ובן", "סורר", "ומורה", "וזקן", "ממרא", "ועדים", "זוממין"]) ∧
    (classes137.take 1 = ["המסית"] ∧ (classes137.drop 1).take 3 = ["ובן","סורר","ומורה"] ∧ classes137.drop 4 = ["וזקן","ממרא","ועדים","זוממין"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 4 = ["וכל", "העם", "וכל", "ישראל"] ∧
     (words.drop 19).take 9 = ["בעדים", "זוממין", "כתיב", "והנשארי'", "דלא", "כולי", "עלמא", "חזו", "לסהדותא:"]) ∧
    (audience137.take 4 = ["בעדים","זוממין","כתיב","והנשארי'"] ∧ audience137.drop 4 = ["דלא","כולי","עלמא","חזו","לסהדותא:"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProclamationAndTheRemainingWitnesses
