import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 78a:13–15. At three kav to two tenths, count in thirds of a tenth: six tenths and two thirds, the six tenths and more of the Mishna. Only what is called matzot is brought, which excludes the poached kind. -/
namespace Talmud.NaziriteLoaves
open Catalog

def paragraph13 : List String := ["תנו", "רבנן", "(ויקרא", "ז,", "יג)", "שלמיו", "לרבות", "שלמי", "נזיר", "לעשרת", "קבין", "ירושלמיות", "ולרביעית", "שמן"]
def paragraph14 : List String := ["יכול", "לכל", "מה", "שאמור", "בענין", "תלמוד", "לאמר", "מצות"]
def paragraph15 : List String := ["מאי", "תלמודא", "אמר", "רב", "פפא", "דבר", "שנאמר", "בו", "מצות", "לאפוקי", "רבוכה", "דלא", "נאמר", "בו", "מצות", "דבי", "רבי", "ישמעאל", "תנא", "מצות", "כלל", "חלות", "ורקיקין", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "חלות", "ורקיקין", "אין", "מידי", "אחרינא", "לא:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev brought (calledMatzot poached : Bool) := calledMatzot && !poached

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 25).take 2 = ["רב", "פפא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((paragraph15.drop 15).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (kav thirds : Nat) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     (words.drop 9).take 5 = ["לעשרת", "קבין", "ירושלמיות", "ולרביעית", "שמן"]) ∧
    (kav = 10 → thirds = 2 * kav → thirds / 3 = 6 ∧ thirds % 3 = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     (words.drop 27).take 6 = ["דבר", "שנאמר", "בו", "מצות", "לאפוקי", "רבוכה"]) ∧
    (brought true p = !p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.NaziriteLoaves
