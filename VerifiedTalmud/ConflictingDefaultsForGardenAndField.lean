import VerifiedTalmud.Catalog
/-! 4a:12–13. The opening suggests no duty for a garden absent custom. The closing suggests a duty for a field. The objection takes a garden to have at least as strong a claim. The challenge forces the field duty to fail under that premise. This is an objection before the resolution. -/
namespace Talmud.ConflictingDefaultsForGardenAndField
open Catalog

def paragraph12 : List String := ["וכן", "בגינה", "מקום", "שנהגו", "לגדור", "מחייבין", "אותו:", "הא", "גופא", "קשיא", "אמרת", "וכן", "בגינה", "מקום", "שנהגו", "לגדור", "מחייבין", "אותו", "הא", "סתמא", "אין", "מחייבין", "אותו"]
def paragraph13 : List String := ["אימא", "סיפא", "אבל", "בקעה", "מקום", "שנהגו", "שלא", "לגדור", "אין", "מחייבין", "אותו", "הא", "סתמא", "מחייבין", "אותו", "השתא", "סתם", "גינה", "אמרת", "לא", "סתם", "בקעה", "מיבעיא"]

def words : List String := paragraph12 ++ paragraph13
abbrev consistent115 (garden field : Bool) := field = true → garden = true

theorem textualCase  :
    ((words.drop 18).take 5 = ["הא", "סתמא", "אין", "מחייבין", "אותו"] ∧
     (words.drop 34).take 4 = ["הא", "סתמא", "מחייבין", "אותו"]) ∧
    (¬ consistent115 false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 38).take 8 = ["השתא", "סתם", "גינה", "אמרת", "לא", "סתם", "בקעה", "מיבעיא"]) ∧
    (consistent115 false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ConflictingDefaultsForGardenAndField
