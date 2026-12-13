import VerifiedTalmud.Catalog
/-! 88b:6. Count the outward distances in mil under Rabbi Yehoshua ben Levi’s account. Splitting the sequence does not alter the total. Assume the angels lead the people all the way back after each utterance. The total distance walked is then twenty-four mil per cycle, with no net displacement. -/
namespace Talmud.RetreatAndReturnAtSinai
open Catalog

def words : List String := ["ואריב\"ל", "כל", "דיבור", "ודיבור", "שיצא", "מפי", "הקב\"ה", "יצתה", "נשמתן", "של", "ישראל", "שנאמר", "(שיר", "השירים", "ה,", "ו)", "נפשי", "יצאה", "בדברו", "ומאחר", "שמדיבור", "ראשון", "יצתה", "נשמתן", "דיבור", "שני", "היאך", "קיבלו", "הוריד", "טל", "שעתיד", "להחיות", "בו", "מתים", "והחיה", "אותם", "שנאמר", "(תהלים", "סח,", "י)", "גשם", "נדבות", "תניף", "אלהים", "נחלתך", "ונלאה", "אתה", "כוננתה", "ואמר", "ר'", "יהושע", "בן", "לוי", "כל", "דיבור", "ודיבור", "שיצא", "מפי", "הקב\"ה", "חזרו", "ישראל", "לאחוריהן", "י\"ב", "מיל", "והיו", "מלאכי", "השרת", "מדדין", "אותן", "שנאמר", "(תהלים", "סח,", "יג)", "מלאכי", "צבאות", "ידודון", "ידודון", "אל", "תיקרי", "ידודון", "אלא", "ידדון:"]

def outward (n : Nat) := 12 * n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 50).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 1).take 3 = ["כל", "דיבור", "ודיבור"] ∧
     (words.drop 59).take 5 = ["חזרו", "ישראל", "לאחוריהן", "י\"ב", "מיל"]) ∧
    (outward (a+b) = outward a + outward b) := by
  refine ⟨by decide, ?_⟩
  unfold outward
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 59).take 5 = ["חזרו", "ישראל", "לאחוריהן", "י\"ב", "מיל"] ∧
     (words.drop 64).take 5 = ["והיו", "מלאכי", "השרת", "מדדין", "אותן"]) ∧
    (outward n + outward n = 24*n ∧ outward n - outward n = 0) := by
  refine ⟨by decide, ?_⟩
  unfold outward
  omega

end Talmud.RetreatAndReturnAtSinai
