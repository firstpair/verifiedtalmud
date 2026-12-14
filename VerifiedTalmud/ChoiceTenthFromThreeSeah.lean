import VerifiedTalmud.Catalog
/-! 63b:11. Assume the ephah equals three seah and the issaron is a tenth of an ephah. Both come from outside this sentence. The flag marks Shabbat. The Rabbis hold the same quantity on either day. -/
namespace Talmud.ChoiceTenthFromThreeSeah
open Catalog

def words : List String := ["גמ׳", "בשלמא", "רבנן", "קא", "סברי", "עשרון", "מובחר", "בשלשה", "סאין", "אתי", "ולא", "שנא", "בחול", "ולא", "שנא", "בשבת"]

abbrev seahs (_sabbath : Bool) : Nat := 3

theorem textualCase (e s i : Nat) :
    ((words.drop 5).take 5 = ["עשרון", "מובחר", "בשלשה", "סאין", "אתי"]) ∧
    (e = 3 * s → 10 * i = e → 10 * i = 3 * s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    ((words.drop 10).take 6 = ["ולא", "שנא", "בחול", "ולא", "שנא", "בשבת"]) ∧
    (seahs a = seahs b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ChoiceTenthFromThreeSeah
