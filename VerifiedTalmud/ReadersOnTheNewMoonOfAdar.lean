import VerifiedTalmud.Catalog
/-! 29b:12–15. d counts those reading the day’s portion. On an ordinary Shabbat New Moon six read the Shabbat portion and one the New Moon; here all seven read in the New Moon portion. Same count. On the view that one returns to the haftara order, today three read the day’s portion and four the New Moon, still seven readers in all. -/
namespace Talmud.ReadersOnTheNewMoonOfAdar
open Catalog

def paragraph12 : List String := ["אלא", "למ\"ד", "צו", "את", "קרבני", "מאי", "שני", "שני", "דאילו", "ראשי", "חדשים", "קרו", "שיתא", "בעניינא", "דיומא", "וחד", "בדראש", "חודש", "ואילו", "האידנא", "כולהו", "בדראש", "חודש"]
def paragraph13 : List String := ["הניחא", "למאן", "דאמר", "לסדר", "פרשיות", "הוא", "חוזר"]
def paragraph14 : List String := ["אלא", "למאן", "דאמר", "לסדר", "הפטרות", "הוא", "חוזר", "ופרשתא", "דיומא", "קרינן", "מאי", "שני"]
def paragraph15 : List String := ["שני", "דאילו", "ראשי", "חדשים", "קרו", "שיתא", "בעניינא", "דיומא", "וחד", "קרי", "בדראש", "חודש", "ואילו", "האידנא", "קרו", "תלתא", "בעניינא", "דיומא", "וארבעה", "קרו", "בדראש", "חודש"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev readers (dayPortion newMoon : Nat) : Nat := dayPortion + newMoon

theorem textualCase (d : Nat) :
    ((words.drop 18).take 5 = ["ואילו", "האידנא", "כולהו", "בדראש", "חודש"]) ∧
    (d = 0 → readers d (7 - d) = 7) := by
  refine ⟨by decide, ?_⟩
  unfold readers
  omega

theorem consequence (d : Nat) :
    ((words.drop 54).take 10 = ["ואילו", "האידנא", "קרו", "תלתא", "בעניינא", "דיומא", "וארבעה", "קרו", "בדראש", "חודש"]) ∧
    (d = 3 → readers d (7 - d) = 7 ∧ 7 - d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold readers
  omega

end Talmud.ReadersOnTheNewMoonOfAdar
