import VerifiedTalmud.Catalog
/-! 16a:12–14. One clause teaches detached produce, the other produce still attached; each case has its own verse. Had only detached produce been taught, one would say it counts because it was valued, but not attached produce; and the reverse. One verse alone leaves the other case uncovered. -/
namespace Talmud.DetachedAndAttachedVerses
open Catalog

def paragraph12 : List String := ["הכשיר", "מרישא", "דקרא", "שמעת", "ליה", "מכל", "האוכל", "אשר", "יאכל", "וגו'", "חד", "בתלושין", "וחד", "במחוברין"]
def paragraph13 : List String := ["וצריכי", "דאי", "אשמעינן", "בתלושין", "משום", "דאחשבינהו", "אבל", "מחוברין", "אימא", "לא"]
def paragraph14 : List String := ["ואי", "תנא", "מחוברין", "משום", "דקיימי", "בדוכתייהו", "חשיבי", "אבל", "תלושין", "אימא", "לא", "צריכי"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev covers (detachedVerse attachedVerse attached : Bool) : Bool := if attached then attachedVerse else detachedVerse

theorem textualCase (a : Bool) :
    ((words.drop 10).take 4 = ["חד", "בתלושין", "וחד", "במחוברין"]) ∧
    (covers true true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 20).take 4 = ["אבל", "מחוברין", "אימא", "לא"]) ∧
    (covers true false true = false ∧ covers false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DetachedAndAttachedVerses
