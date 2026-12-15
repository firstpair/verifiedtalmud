import VerifiedTalmud.Catalog
/-! 50b:9. Track the joint designation through this route alone. For a completed transfer require both familiarity and specification of the location. -/
namespace Talmud.DelegatingTheDistantRestingPlace
open Catalog

def words : List String := ["היו", "שנים", "אחד", "מכיר", "ואחד", "שאינו", "מכיר", "זה", "שאינו", "מכיר", "מוסר", "שביתתו", "למכיר", "והמכיר", "אומר", "שביתתי", "במקום", "פלוני"]

abbrev shared (knows delegated specified : Bool) := knows && delegated && specified

theorem textualCase (d : Bool) :
    ((words.drop 7).take 6 = ["זה", "שאינו", "מכיר", "מוסר", "שביתתו", "למכיר"]) ∧
    (shared true d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (k s : Bool) :
    ((words.drop 13).take 5 = ["והמכיר", "אומר", "שביתתי", "במקום", "פלוני"]) ∧
    (shared k true s = true ↔ k = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.DelegatingTheDistantRestingPlace
