import VerifiedTalmud.Catalog
/-! 31b:13–14. The first flag says there were two sets of witnesses; the second that both denied together; the third that this witness denied first. Together both are liable; in turn the first is liable and the second exempt, since once the first denied the testimony could no longer stand. With two sets the testimony could still be established through the second set, so both sets are liable whatever the order. -/
namespace Talmud.WitnessesDenyingTogetherOrInTurn
open Catalog

def paragraph13 : List String := ["כפרו", "שניהן", "כאחד", "שניהן", "חייבין", "בזה", "אחר", "זה", "הראשון", "חייב", "והשני", "פטור", "כפר", "אחד", "והודה", "אחד", "הכופר", "חייב"]
def paragraph14 : List String := ["היו", "שתי", "כיתי", "עדים", "כפרה", "הראשונה", "ואח\"כ", "כפרה", "השניה", "שתיהן", "חייבות", "מפני", "שהעדות", "יכולה", "להתקיים", "בשתיהן:"]

def words : List String := paragraph13 ++ paragraph14
abbrev deniersLiable (twoSets together firstToDeny : Bool) : Bool := twoSets || together || firstToDeny

theorem textualCase (f : Bool) :
    ((words.drop 0).take 5 = ["כפרו", "שניהן", "כאחד", "שניהן", "חייבין"]) ∧
    (deniersLiable false true f = true ∧ deniersLiable false false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (t f : Bool) :
    ((words.drop 27).take 7 = ["שתיהן", "חייבות", "מפני", "שהעדות", "יכולה", "להתקיים", "בשתיהן:"]) ∧
    (deniersLiable true t f = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases f <;> decide

end Talmud.WitnessesDenyingTogetherOrInTurn
