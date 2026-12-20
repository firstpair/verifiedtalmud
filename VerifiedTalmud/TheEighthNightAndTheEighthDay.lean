import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 81a:1. Count completed days from birth. A condition expressed affirmatively from the eighth day excludes the preceding seven. Rabbi Zeira argues from the form of that condition concerning the type of prohibition. The calculation isolates the temporal premise. Rabbi Apturiki sets the seven days beside the daytime requirement. The light flag distinguishes the night opening the next day from its daytime. Only one half-day state permits dedication while still delaying acceptance. -/
namespace Talmud.TheEighthNightAndTheEighthDay
open Catalog

def words : List String := ["נתקו", "לעשה", "מאי", "טעמא", "דאמר", "קרא", "(ויקרא", "כב,", "כז)", "מיום", "השמיני", "והלאה", "ירצה", "מיום", "השמיני", "אין", "מעיקרא", "לא", "לאו", "הבא", "מכלל", "עשה", "עשה"]
def context80bp12 : List String := ["רבי", "זירא", "אמר", "הנח", "למחוסר", "זמן", "דהכתוב"]
def context81ap2 : List String := ["והא", "מיבעיא", "ליה", "לכדרבי", "אפטוריקי", "דרבי", "אפטוריקי", "רמי", "כתיב", "(ויקרא", "כב,", "כז)", "והיה", "שבעת", "ימים", "תחת", "אמו", "הא", "לילה", "חזי", "וכתיב", "מיום", "השמיני", "והלאה", "ירצה", "מיום", "השמיני", "והלאה", "אין", "לילה", "לא"]
def context81ap3 : List String := ["הא", "כיצד", "לילה", "לקדושה", "יום", "להרצאה", "כתיב", "קרא", "אחרינא", "(שמות", "כב,", "כט)", "כן", "תעשה", "לשורך", "לצאנך"]


def dedicate (completed : Nat) := 7 ≤ completed
def accepted (completed : Nat) (light : Bool) := 7 < completed ∨ (completed = 7 ∧ light = true)

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((context80bp12.drop 0).take 2 = ["רבי", "זירא"]) else
  if p = «rabbi-apturiki» then decide ((context81ap2.drop 4).take 1 = ["אפטוריקי"]) else
  false

theorem positiveForm (n : Nat) :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 2 = ["נתקו", "לעשה"] ∧
     (words.drop 13).take 5 = ["מיום", "השמיני", "אין", "מעיקרא", "לא"]) ∧
    (accepted n true ↔ 8 ≤ n + 1) := by
  refine ⟨by decide, ?_⟩
  simp [accepted]
  omega

theorem interval (n : Nat) (light : Bool) :
    (inPassage «rabbi-apturiki» = true ∧
     (context81ap3.drop 2).take 4 = ["לילה", "לקדושה", "יום", "להרצאה"] ∧
     (context81ap2.drop 12).take 5 = ["והיה", "שבעת", "ימים", "תחת", "אמו"] ∧
     (words.drop 9).take 4 = ["מיום", "השמיני", "והלאה", "ירצה"]) ∧
    ((dedicate n ∧ ¬accepted n light) ↔ n = 7 ∧ light = false) := by
  refine ⟨by decide, ?_⟩
  cases light <;> simp [dedicate, accepted] <;> omega

end Talmud.TheEighthNightAndTheEighthDay
