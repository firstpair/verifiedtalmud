import VerifiedTalmud.Catalog
/-! 44b:14–15. Limit the predicate to the ground for compulsory emancipation in the corrected version. Treat actual voluntary departure as a premise rather than an obligation and require the subsequent sale. -/
namespace Talmud.FollowingToSyriaAndIntentToReturn
open Catalog

def paragraph14 : List String := ["והתניא", "יוצא", "העבד", "אחר", "רבו", "לסוריא", "יוצא", "לא", "סגי", "דלא", "נפיק", "והתנן", "ואין", "הכל", "מוציאין"]
def paragraph15 : List String := ["אלא", "יצא", "העבד", "אחר", "רבו", "לסוריא", "ומכרו", "רבו", "שם", "אם", "דעת", "רבו", "לחזור", "כופין", "אותו", "ואם", "אין", "דעת", "רבו", "לחזור", "אין", "כופין", "אותו"]

def words : List String := paragraph14 ++ paragraph15
abbrev releaseCase (followed sold returns : Bool) := followed && sold && returns

theorem textualCase (r : Bool) :
    ((words.drop 15).take 9 = ["אלא", "יצא", "העבד", "אחר", "רבו", "לסוריא", "ומכרו", "רבו", "שם"] ∧
     (words.drop 24).take 6 = ["אם", "דעת", "רבו", "לחזור", "כופין", "אותו"]) ∧
    (releaseCase true true r = r ∧ releaseCase true false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f s : Bool) :
    ((words.drop 6).take 5 = ["יוצא", "לא", "סגי", "דלא", "נפיק"] ∧
     (words.drop 30).take 8 = ["ואם", "אין", "דעת", "רבו", "לחזור", "אין", "כופין", "אותו"]) ∧
    (releaseCase f s true ≠ releaseCase f s false ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.FollowingToSyriaAndIntentToReturn
