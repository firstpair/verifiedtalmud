import VerifiedTalmud.Catalog
/-! 10b:4–6. Fix the fats at issue. Compare the proposed restriction to the Festival with year-round coverage. Test only the objection based on the general overnight verse at this stage of the argument. -/
namespace Talmud.FestivalAsAnOfferingOrATime
open Catalog

def paragraph4 : List String := ["דלמא", "הכי", "קאמר", "רחמנא", "אכלו", "ושתו", "וחוגו", "חגא", "קמאי", "לא", "סלקא", "דעתך", "דכתיב", "(שמות", "כג,", "יח)", "ולא", "ילין", "חלב", "חגי", "עד", "בקר", "ואי", "סלקא", "דעתך", "דחוגא", "הוא", "תרבא", "לחגא", "אית", "ליה"]
def paragraph5 : List String := ["ודלמא", "הכי", "קאמר", "רחמנא", "חלב", "הבא", "בזמן", "חג", "לא", "ילין"]
def paragraph6 : List String := ["אלא", "מעתה", "הבא", "בזמן", "חג", "הוא", "דלא", "ילין", "הא", "דכל", "השנה", "כולה", "ילין", "(ויקרא", "ו,", "ב)", "כל", "הלילה", "עד", "הבקר", "כתיב"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev covered (timeOnly festival : Bool) := !timeOnly || festival

theorem textualCase (f : Bool) :
    ((words.drop 35).take 6 = ["חלב", "הבא", "בזמן", "חג", "לא", "ילין"] ∧
     (words.drop 41).take 13 = ["אלא", "מעתה", "הבא", "בזמן", "חג", "הוא", "דלא", "ילין", "הא", "דכל", "השנה", "כולה", "ילין"]) ∧
    (covered true f ≠ covered false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (t : Bool) :
    ((words.drop 49).take 5 = ["הא", "דכל", "השנה", "כולה", "ילין"] ∧
     (words.drop 57).take 5 = ["כל", "הלילה", "עד", "הבקר", "כתיב"]) ∧
    (covered t false = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FestivalAsAnOfferingOrATime
