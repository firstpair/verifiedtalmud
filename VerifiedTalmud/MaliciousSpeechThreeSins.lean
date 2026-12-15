import VerifiedTalmud.Catalog
/-! 15b:18–20. Idolatry, forbidden relations and bloodshed are each called “great” in the singular, and malicious speech “great things”: one each makes three. The first flag marks the plural, the second that one of the three is lesser and could be left out; none is, so the plural covers all three. -/
namespace Talmud.MaliciousSpeechThreeSins
open Catalog

def paragraph18 : List String := ["תנא", "דבי", "רבי", "ישמעאל", "כל", "המספר", "לשון", "הרע", "מגדיל", "עונות", "כנגד", "שלש", "עבירות", "עבודת", "כוכבים", "וגילוי", "עריות", "ושפיכות", "דמים", "כתיב", "הכא", "לשון", "מדברת", "גדולות", "וכתיב", "בעבודת", "כוכבים", "(שמות", "לב,", "לא)", "אנא", "חטא", "העם", "הזה", "חטאה", "גדולה"]
def paragraph19 : List String := ["בגילוי", "עריות", "כתיב", "(בראשית", "לט,", "ט)", "ואיך", "אעשה", "הרעה", "הגדולה", "הזאת", "בשפיכות", "דמים", "כתיב", "(בראשית", "ד,", "יג)", "גדול", "עוני", "מנשוא"]
def paragraph20 : List String := ["גדולות", "אימא", "תרתי", "הי", "מינייהו", "מפקא"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev sinsMatched (idolatry incest bloodshed : Nat) := idolatry + incest + bloodshed
abbrev pluralMeansAll (pluralGreat oneLesser : Bool) := pluralGreat && !oneLesser

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 9 = ["כנגד", "שלש", "עבירות", "עבודת", "כוכבים", "וגילוי", "עריות", "ושפיכות", "דמים"]) ∧
    (a = 1 → b = 1 → c = 1 → sinsMatched a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold sinsMatched
  omega

theorem consequence (l : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 59).take 3 = ["הי", "מינייהו", "מפקא"]) ∧
    (pluralMeansAll true l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MaliciousSpeechThreeSins
