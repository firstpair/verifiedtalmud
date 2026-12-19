import VerifiedTalmud.Catalog
/-! 43a:4. The flag says whether the verse was stated. Not needed. -/
namespace Talmud.HadItNotBeenStated
open Catalog

def words : List String := ["והא", "האי", "תנא", "נאמר", "קאמר", "אילו", "לא", "נאמר", "קאמר", "וה\"ק", "אילו", "לא", "נאמר", "קרא", "הייתי", "אומר", "גזירה", "שוה", "עכשיו", "שנאמר", "קרא", "גזירה", "שוה", "לא", "צריך"]

abbrev needed3661 (stated : Bool) : Bool := !stated

theorem textualCase  :
    ((words.drop 10).take 8 = ["אילו", "לא", "נאמר", "קרא", "הייתי", "אומר", "גזירה", "שוה"]) ∧
    (needed3661 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 7 = ["עכשיו", "שנאמר", "קרא", "גזירה", "שוה", "לא", "צריך"]) ∧
    (needed3661 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HadItNotBeenStated
