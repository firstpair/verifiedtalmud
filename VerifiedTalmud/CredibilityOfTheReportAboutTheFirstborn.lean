import VerifiedTalmud.Catalog
/-! 36a:17. Use the aligned reading that the priest reports presentation to an expert and that expert’s finding. Only the completeness of the statement is tested. Separate the reported expert finding from a personal assertion. Failure of this test leaves other means of establishing a blemish open. -/
namespace Talmud.CredibilityOfTheReportAboutTheFirstborn
open Catalog

def words : List String := ["מתני׳", "נאמן", "הכהן", "לומר", "הראיתי", "בכור", "זה", "ובעל", "מום", "הוא:"]

abbrev report1557 (shown foundBlemish : Bool) := shown && foundBlemish

theorem textualCase (b : Bool) :
    ((words.drop 1).take 9 = ["נאמן", "הכהן", "לומר", "הראיתי", "בכור", "זה", "ובעל", "מום", "הוא:"]) ∧
    (report1557 true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s b : Bool) :
    ((words.drop 4).take 6 = ["הראיתי", "בכור", "זה", "ובעל", "מום", "הוא:"]) ∧
    (report1557 s b ≠ b ↔ s = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.CredibilityOfTheReportAboutTheFirstborn
