import VerifiedTalmud.Catalog
/-! 41b:10. Count only witnesses besides the parties. Treat two qualified witnesses as the minimum. The witness count is fixed at repayment. This answers only compliance with the request, leaving legal consequences open. -/
namespace Talmud.PrivatePaymentAndTwoLearnedWitnesses
open Catalog

def words : List String := ["ההוא", "דאמר", "ליה", "לחבריה", "כי", "פרעת", "לי", "פרעין", "לי", "באפי", "בי", "תרי", "דתנו", "הלכתא", "אזל", "פרעיה", "בין", "דיליה", "לדיליה", "איתניסו", "הנך", "זוזי"]

abbrev meetsRequest (present learned : Nat) := 2 ≤ learned ∧ learned ≤ present

theorem textualCase (n : Nat) :
    ((words.drop 4).take 10 = ["כי", "פרעת", "לי", "פרעין", "לי", "באפי", "בי", "תרי", "דתנו", "הלכתא"]) ∧
    (meetsRequest 2 n ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold meetsRequest; omega

theorem consequence (n : Nat) :
    ((words.drop 14).take 5 = ["אזל", "פרעיה", "בין", "דיליה", "לדיליה"] ∧
     (words.drop 19).take 3 = ["איתניסו", "הנך", "זוזי"]) ∧
    (¬ meetsRequest 0 n) := by
  refine ⟨by decide, ?_⟩
  unfold meetsRequest; omega

end Talmud.PrivatePaymentAndTwoLearnedWitnesses
