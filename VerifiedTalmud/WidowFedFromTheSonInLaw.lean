import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 139a:19–21. The first flag treats the daughter’s husband as an heir and the second marks an estate that has passed to him. Before it passes to him she is sustained on either view. If the husband is an heir the widow is still sustained; if he were a purchaser she would not be. The ruling reported by Rav Yehuda, the nephew of Rabbi Yosei ben Ḥanina, sustains her. -/
namespace Talmud.WidowFedFromTheSonInLaw
open Catalog

def paragraph19 : List String := ["א\"ל", "רב", "פפא", "לרבא", "לאו", "היינו", "דשלח", "רבין", "באגרתיה", "מי", "שמת", "והניח", "אלמנה", "ובת", "אלמנתו", "נזונת", "מנכסיו", "נשאת", "הבת", "אלמנתו", "נזונת", "מנכסיו", "מתה", "הבת", "אמר", "רב", "יהודה", "בן", "אחותו", "של", "ר'", "יוסי", "(בן)", "חנינא", "ע\"י", "היה", "מעשה", "ואמרו", "אלמנתו", "נזונת", "מנכסיו"]
def paragraph20 : List String := ["אי", "אמרת", "בשלמא", "יורש", "הוי", "משום", "הכי", "אלמנתו", "נזונת", "מנכסיו", "אלא", "אי", "אמרת", "לוקח", "הוי", "אמאי", "נזונת", "מנכסיו"]
def paragraph21 : List String := ["אמר", "אביי", "אי", "לאו", "דשלח", "רבין", "אנן", "לא", "ידעינן", "והא", "תנן", "אלו", "הן", "שאין", "חוזרין", "ביובל", "הבכורה"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev widowFed (husbandIsHeir estateWithHusband : Bool) := !estateWithHusband || husbandIsHeir

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 3 = ["רב", "פפא", "לרבא"]) else
  if p = «rava» then decide ((words.drop 3).take 3 = ["לרבא", "לאו", "היינו"]) else
  if p = «ravin» then decide ((words.drop 6).take 3 = ["דשלח", "רבין", "באגרתיה"]) else
  if p = «rabbi-yehuda-b-the-sister-of-rabbi-yosei-b-hanina» then decide ((words.drop 25).take 5 = ["רב", "יהודה", "בן", "אחותו", "של"]) else
  if p = «abaye» then decide ((words.drop 59).take 4 = ["אמר", "אביי", "אי", "לאו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((paragraph19.drop 30).take 4 = ["ר'", "יוסי", "(בן)", "חנינא"]) else
  false

theorem textualCase (h : Bool) :
    (participant «rabbi-yose-b-chanina» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-yehuda-b-the-sister-of-rabbi-yosei-b-hanina» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 17).take 5 = ["נשאת", "הבת", "אלמנתו", "נזונת", "מנכסיו"]) ∧
    (widowFed h false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (e : Bool) :
    (participant «rabbi-yose-b-chanina» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «ravin» = true ∧
     inPassage «rabbi-yehuda-b-the-sister-of-rabbi-yosei-b-hanina» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 41).take 10 = ["אי", "אמרת", "בשלמא", "יורש", "הוי", "משום", "הכי", "אלמנתו", "נזונת", "מנכסיו"]) ∧
    (widowFed true e = true ∧ widowFed false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WidowFedFromTheSonInLaw
