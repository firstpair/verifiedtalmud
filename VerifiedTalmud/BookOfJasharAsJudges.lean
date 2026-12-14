import VerifiedTalmud.Catalog
/-! 25a:14–15. Rabbi Shmuel bar Nahmani: Judges, where each did what was right in his eyes, and “to teach them war” hints at the bow. The flags mark Judah and a war needing teaching. “Who shall go up for us first? Judah shall go up.” -/
namespace Talmud.BookOfJasharAsJudges
open Catalog

def paragraph14 : List String := ["ר'", "שמואל", "בר", "נחמני", "אמר", "זה", "ספר", "שופטים", "ואמאי", "קרו", "ליה", "ספר", "הישר", "דכתיב", "(שופטים", "יז,", "ו)", "בימים", "ההם", "אין", "מלך", "בישראל", "איש", "הישר", "בעיניו", "יעשה", "והיכא", "רמיזא", "(שופטים", "ג,", "ב)", "למען", "דעת", "דורות", "בני", "ישראל", "ללמדם", "מלחמה", "ואיזו", "היא", "מלחמה", "שצריכה", "לימוד", "הוי", "אומר", "זו", "קשת"]
def paragraph15 : List String := ["ומנלן", "דביהודה", "כתיב", "דכתיב", "(שופטים", "א,", "א)", "מי", "יעלה", "לנו", "בתחלה", "אל", "הכנעני", "להלחם", "בו", "ויאמר", "ה'", "יהודה", "יעלה"]

def words : List String := paragraph14 ++ paragraph15
abbrev taughtBow (judah needsTeaching : Bool) := judah && needsTeaching

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 5).take 3 = ["זה", "ספר", "שופטים"]) ∧
    (taughtBow true true = true ∧ taughtBow false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 64).take 2 = ["יהודה", "יעלה"]) ∧
    (taughtBow j false = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.BookOfJasharAsJudges
