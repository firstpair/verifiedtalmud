import VerifiedTalmud.Catalog
/-! 70b:4–5. He does not desire the death of those who repent, and desires it of the wicked who do not; the flags mark repentance and wickedness. God shows favor before the decree is sealed, not after; the flags mark the time. -/
namespace Talmud.ContradictoryVersesOfDeathAndFavor
open Catalog

def paragraph4 : List String := ["שלשה", "דברי", "אגדה", "כתוב", "אחד", "אומר", "(יחזקאל", "יח,", "לב)", "כי", "לא", "אחפוץ", "במות", "המת", "וכתוב", "אחד", "אומר", "(שמואל", "א", "ב,", "כה)", "כי", "חפץ", "ה'", "להמיתם", "כאן", "בעושין", "תשובה", "כאן", "בשאין", "עושין", "תשובה"]
def paragraph5 : List String := ["כתוב", "אחד", "אומר", "(דברים", "י", ")", "כי", "לא", "ישא", "פנים", "ולא", "יקח", "שוחד", "וכתוב", "אחד", "אומר", "(במדבר", "ו,", "כו)", "ישא", "ה'", "פניו", "אליך", "כאן", "קודם", "גזר", "דין", "כאן", "לאחר", "גזר", "דין"]

def words : List String := paragraph4 ++ paragraph5
abbrev wantsDeath (repents wicked : Bool) := wicked && !repents
abbrev showsFavor (beforeDecree afterDecree : Bool) := beforeDecree && !afterDecree

theorem textualCase (w : Bool) :
    ((words.drop 25).take 7 = ["כאן", "בעושין", "תשובה", "כאן", "בשאין", "עושין", "תשובה"]) ∧
    (wantsDeath true w = false ∧ wantsDeath false true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a : Bool) :
    ((words.drop 55).take 8 = ["כאן", "קודם", "גזר", "דין", "כאן", "לאחר", "גזר", "דין"]) ∧
    (showsFavor true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ContradictoryVersesOfDeathAndFavor
