import VerifiedTalmud.Catalog
/-! 52b:4–6. For a misplaced first application, ask whether the opposite area ever receives a remainder. Only the upper animal offering has that feature here. The inner offering supplies the counterexample. The outside receives the remainder, yet initial placement outside fails. -/
namespace Talmud.InitialPlacementAndTheLaterRemainder
open Catalog

def paragraph4 : List String := ["ודין", "הוא", "נאמרו", "דמים", "למעלה", "ונאמרו", "דמים", "למטן", "מה", "דמים", "האמורים", "למטן", "שנתנן", "למעלן", "לא", "כיפר", "אף", "דמים", "האמורים", "למעלן", "אם", "נתן", "למטה", "לא", "כיפר"]
def paragraph5 : List String := ["לא", "אם", "אמרת", "בתחתונים", "שניתנין", "בנתינה", "למעלה", "שאין", "סופן", "למעלן", "לא", "כיפר", "תאמר", "בעליונים", "שנתנן", "למטה", "שיש", "מהן", "קרב", "למטה"]
def paragraph6 : List String := ["דמים", "(שיריים)", "הפנימיים", "יוכיחו", "שיש", "מהן", "קרב", "בחוץ", "ואם", "נתנן", "בתחלה", "בחוץ", "לא", "כיפר"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev later1283 (upper : Bool) := upper = true
abbrev sufficient1283 (later initial : Bool) := later = true → initial = true

theorem textualCase  :
    ((words.drop 8).take 8 = ["מה", "דמים", "האמורים", "למטן", "שנתנן", "למעלן", "לא", "כיפר"] ∧
     (words.drop 41).take 4 = ["שיש", "מהן", "קרב", "למטה"]) ∧
    (¬ later1283 false ∧ later1283 true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 49).take 10 = ["שיש", "מהן", "קרב", "בחוץ", "ואם", "נתנן", "בתחלה", "בחוץ", "לא", "כיפר"]) ∧
    (¬ sufficient1283 true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InitialPlacementAndTheLaterRemainder
