import VerifiedTalmud.Catalog
/-! 31b:10–11. Ravina infers liability from the first clause and Rav Aḥa requires entry into the thief’s domain. Both names have several bearers and are not linked. Until the animal enters the thief’s domain it is still called the owner’s domain. -/
namespace Talmud.DraggedOutOfTheOwnersDomain
open Catalog

def paragraph10 : List String := ["רבינא", "דייק", "מרישא", "רב", "אחא", "דייק", "מסיפא", "רבינא", "דייק", "מרישא", "היה", "מושכו", "ויוצא", "ומת", "ברשות", "בעלים", "פטור", "טעמא", "דמת", "ברשות", "בעלים", "הא", "הוציאו", "מרשות", "בעלים", "ומת", "חייב", "רב", "אחא", "דייק", "מסיפא", "הגביהו", "או", "שהוציאו", "הוצאה", "דומיא", "דהגבהה", "מה", "הגבהה", "דאתי", "לרשותיה", "אף", "הוצאה", "נמי", "דאתי", "לרשותיה"]
def paragraph11 : List String := ["לרב", "אחא", "קשיא", "רישא", "לרבינא", "קשיא", "סיפא", "רישא", "לרב", "אחא", "לא", "קשיא", "כמה", "דלא", "אתי", "לרשותיה", "רשות", "בעלים", "קרינא", "ביה", "סיפא", "לרבינא", "לא", "קשיא", "הוצאה", "דומיא", "דהגבהה", "לא", "אמרינן:"]

def words : List String := paragraph10 ++ paragraph11
abbrev firstInference (leftOwnersDomain : Bool) := leftOwnersDomain
abbrev secondInference (enteredThiefsDomain : Bool) := enteredThiefsDomain
abbrev stillOwners (enteredThiefsDomain : Bool) := !enteredThiefsDomain

theorem textualCase  :
    ((words.drop 21).take 6 = ["הא", "הוציאו", "מרשות", "בעלים", "ומת", "חייב"] ∧
     (words.drop 37).take 9 = ["מה", "הגבהה", "דאתי", "לרשותיה", "אף", "הוצאה", "נמי", "דאתי", "לרשותיה"]) ∧
    (firstInference true = true ∧ secondInference false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 58).take 8 = ["כמה", "דלא", "אתי", "לרשותיה", "רשות", "בעלים", "קרינא", "ביה"]) ∧
    (stillOwners e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DraggedOutOfTheOwnersDomain
