import VerifiedTalmud.Catalog
/-! 110b:23–24. The flags record residence in the Land and a Jewish majority in the town. David’s complaint is read as concerning departure from the Land. The town’s majority plays no part. -/
namespace Talmud.DwellingInTheLand
open Catalog

def paragraph23 : List String := ["ת\"ר", "לעולם", "ידור", "אדם", "בא\"י", "אפי'", "בעיר", "שרובה", "עובדי", "כוכבים", "ואל", "ידור", "בחו\"ל", "ואפילו", "בעיר", "שרובה", "ישראל", "שכל", "הדר", "בארץ", "ישראל", "דומה", "כמי", "שיש", "לו", "אלוה", "וכל", "הדר", "בחוצה", "לארץ", "דומה", "כמי", "שאין", "לו", "אלוה", "שנא'", "(ויקרא", "כה,", "לח)", "לתת", "לכם", "את", "ארץ", "כנען", "להיות", "לכם", "לאלהים"]
def paragraph24 : List String := ["וכל", "שאינו", "דר", "בארץ", "אין", "לו", "אלוה", "אלא", "לומר", "לך", "כל", "הדר", "בחו\"ל", "כאילו", "עובד", "עבודת", "כוכבים", "וכן", "בדוד", "הוא", "אומר", "(שמואל", "א", "כו,", "יט)", "כי", "גרשוני", "היום", "מהסתפח", "בנחלת", "ה'", "לאמר", "לך", "עבוד", "אלהים", "אחרים", "וכי", "מי", "אמר", "לו", "לדוד", "לך", "עבוד", "אלהים", "אחרים", "אלא", "לומר", "לך", "כל", "הדר", "בחו\"ל", "כאילו", "עובד", "עבודת", "כוכבים"]

def words : List String := paragraph23 ++ paragraph24
abbrev preferred (inLand _majorityIsrael : Bool) := inLand

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 87).take 1 = ["לדוד"]) else
  false

theorem textualCase (l m : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 13).take 4 = ["ואפילו", "בעיר", "שרובה", "ישראל"]) ∧
    (preferred l m = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases m <;> decide

theorem consequence (l a b : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 83).take 9 = ["וכי", "מי", "אמר", "לו", "לדוד", "לך", "עבוד", "אלהים", "אחרים"]) ∧
    (preferred l a = preferred l b) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> cases b <;> decide

end Talmud.DwellingInTheLand
