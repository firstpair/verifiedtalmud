import VerifiedTalmud.Catalog
/-! 87a:5–6. If one commandment is barred to the estranged, the whole Torah is barred to apostates all the more. The model keeps both grounds. The line cites the view that Moses added a day on his own understanding. -/
namespace Talmud.BrokenTabletsAndAddedDay
open Catalog

def paragraph5 : List String := ["שבר", "את", "הלוחות", "מאי", "דריש", "אמר", "ומה", "פסח", "שהוא", "אחד", "מתרי\"ג", "מצות", "אמרה", "תורה", "(שמות", "יב,", "מג)", "וכל", "בן", "נכר", "לא", "יאכל", "בו", "התורה", "כולה", "[כאן]", "וישראל", "מומרים", "על", "אחת", "כמה", "וכמה", "ומנלן", "דהסכים", "הקב\"ה", "על", "ידו", "שנאמר", "(שמות", "לד,", "א)", "אשר", "שברת", "ואמר", "ר\"ל", "יישר", "כחך", "ששיברת"]
def paragraph6 : List String := ["ת\"ש", "(שמות", "יט,", "יא)", "והיו", "נכונים", "ליום", "השלישי", "קשיא", "לר'", "יוסי", "הא", "אמרינן", "יום", "אחד", "הוסיף", "משה", "מדעתו", "ת\"ש", "שלישי", "שלישי", "בחדש", "ושלישי", "בשבת", "קשיא", "לרבנן", "אמרי", "לך", "רבנן", "הא", "מני", "ר'", "יוסי", "היא"]

def words : List String := paragraph5 ++ paragraph6
abbrev barred (stranger apostate : Bool) := stranger || apostate

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 64).take 2 = ["משה", "מדעתו"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 17).take 6 = ["וכל", "בן", "נכר", "לא", "יאכל", "בו"]) ∧
    (barred false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (commanded : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 61).take 5 = ["יום", "אחד", "הוסיף", "משה", "מדעתו"]) ∧
    (commanded = 2 → commanded + 1 = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BrokenTabletsAndAddedDay
