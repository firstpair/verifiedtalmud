import VerifiedTalmud.Catalog
/-! 67b:2. Count the ten addressees present, including one writer. Leave witness signatures outside this comparison. Count the carrier once and the remaining members separately. -/
namespace Talmud.AllTenPresentForWritingAndDelivery
open Catalog

def words : List String := ["אמר", "לעשרה", "כתבו", "גט:", "ת\"ר", "אמר", "לעשרה", "כתבו", "גט", "ותנו", "לאשתי", "אחד", "כותב", "על", "ידי", "כולם", "כולכם", "כתובו", "אחד", "כותב", "במעמד", "כולם", "הוליכו", "גט", "לאשתי", "אחד", "מוליך", "ע\"י", "כולם", "כולכם", "הוליכו", "אחד", "מוליך", "במעמד", "כולם"]

abbrev ordinaryMandate (presentCount : Nat) := 1 ≤ presentCount ∧ presentCount ≤ 10
abbrev collectiveMandate (presentCount : Nat) := ordinaryMandate presentCount ∧ presentCount = 10

theorem textualCase (n : Nat) :
    ((words.drop 11).take 11 = ["אחד", "כותב", "על", "ידי", "כולם", "כולכם", "כתובו", "אחד", "כותב", "במעמד", "כולם"]) ∧
    (ordinaryMandate n ∧ ¬ collectiveMandate n ↔ 1 ≤ n ∧ n ≤ 9) := by
  refine ⟨by decide, ?_⟩
  unfold collectiveMandate ordinaryMandate
  omega

theorem consequence (n : Nat) :
    ((words.drop 29).take 6 = ["כולכם", "הוליכו", "אחד", "מוליך", "במעמד", "כולם"]) ∧
    (collectiveMandate (1+n) ↔ n = 9) := by
  refine ⟨by decide, ?_⟩
  unfold collectiveMandate ordinaryMandate
  omega

end Talmud.AllTenPresentForWritingAndDelivery
