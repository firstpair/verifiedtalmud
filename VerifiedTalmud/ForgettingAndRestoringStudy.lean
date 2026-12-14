import VerifiedTalmud.Catalog
/-! 13b:1–2. The flag marks the handle of a hoe; nothing is spared. Five are listed, and some add one more. -/
namespace Talmud.ForgettingAndRestoringStudy
open Catalog

def paragraph1 : List String := ["רב", "פפא", "אמר", "אפילו", "שופתא", "מרא", "גייצי"]
def paragraph2 : List String := ["ת\"ר", "חמשה", "דברים", "משכחים", "את", "הלימוד", "האוכל", "ממה", "שאוכל", "עכבר", "וממה", "שאוכל", "חתול", "והאוכל", "לב", "של", "בהמה", "והרגיל", "בזיתים", "והשותה", "מים", "של", "שיורי", "רחיצה", "והרוחץ", "רגליו", "זו", "על", "גבי", "זו", "ויש", "אומרים", "אף", "המניח", "כליו", "תחת", "מראשותיו", "חמשה", "דברים", "משיבים", "את", "הלימוד", "פת", "פחמין", "וכל", "שכן", "פחמין", "עצמן", "והאוכל", "ביצה", "מגולגלת", "בלא", "מלח", "והרגיל", "בשמן", "זית", "והרגיל", "ביין", "ובשמים", "והשותה", "מים", "של", "שיורי", "עיסה", "ויש", "אומרים", "אף", "הטובל", "אצבעו", "במלח", "ואוכל"]

def words : List String := paragraph1 ++ paragraph2
abbrev spared (hoeHandle : Bool) := hoeHandle && false

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 4 = ["אפילו", "שופתא", "מרא", "גייצי"]) ∧
    (spared h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f extra : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 8).take 5 = ["חמשה", "דברים", "משכחים", "את", "הלימוד"]) ∧
    (f = 5 → extra = 1 → f + extra = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ForgettingAndRestoringStudy
