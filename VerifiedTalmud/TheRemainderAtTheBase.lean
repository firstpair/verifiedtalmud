import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 52a:13. For the anointed priest’s bull, compare a duty to pour the remaining blood with making it a condition of atonement. Keep the main applications as a separate condition. On the interpretation following Rabbi Yishmael’s discussion, preserve the positive duty even when it does not prevent atonement. Keep the printed parenthesis and bracket in the quotation. -/
namespace Talmud.TheRemainderAtTheBase
open Catalog

def words : List String := ["יכול", "יעכבנו", "תלמוד", "לומר", "ואת", "כל", "(הדם)", "[הפר]", "ישפך"]
def context52ap11 : List String := ["יכול", "יעכבנו", "ת\"ל", "(ויקרא", "טז,", "כ)", "וכלה", "מכפר", "את", "הקדש", "שלמו", "כל", "הכפרות", "כולן", "דברי", "רבי", "ישמעאל"]
def context52ap6 : List String := ["מאי", "בינייהו", "אמר", "רב", "אדא", "בר", "אהבה", "שירים", "מעכבים", "איכא", "בינייהו", "מר", "סבר", "מעכבי", "ומר", "סבר", "לא", "מעכבי"]
def context52ap12 : List String := ["קל", "וחומר", "לפר", "כהן", "משיח", "(משעיר", "נשיא)", "מעתה", "ומה", "מי", "שאין", "נכנס", "דמו", "לפנים", "לא", "חובה", "ולא", "מצוה", "טעון", "יסוד", "מי", "שנכנס", "דמו", "לפנים", "בין", "לחובה", "בין", "למצוה", "אינו", "דין", "שטעון", "יסוד"]
def context52ap14 : List String := ["נתקו", "הכתוב", "לעשה", "ועשאו", "שירי", "מצוה", "לומר", "לך", "שירים", "אין", "מעכבין"]


def atoned (main remainder indispensable : Bool) := main && (!indispensable || remainder)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context52ap11.drop 15).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((context52ap6.drop 3).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem pointOfDispute (main r : Bool) :
    (inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     (context52ap12.drop 0).take 5 = ["קל", "וחומר", "לפר", "כהן", "משיח"] ∧
     (words.drop 0).take 2 = ["יכול", "יעכבנו"]) ∧
    (atoned main r true ≠ atoned main r false ↔ main = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases main <;> cases r <;> decide

theorem commandStillStands (main r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context52ap14.drop 8).take 3 = ["שירים", "אין", "מעכבין"] ∧
     (words.drop 4).take 5 = ["ואת", "כל", "(הדם)", "[הפר]", "ישפך"]) ∧
    ((atoned main r false = true ∧ r = false) ↔ main = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases main <;> cases r <;> decide

end Talmud.TheRemainderAtTheBase
