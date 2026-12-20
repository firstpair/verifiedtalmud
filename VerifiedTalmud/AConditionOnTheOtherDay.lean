import VerifiedTalmud.Catalog
/-! 15a:4, 15a:12. In Rav Yehuda’s report of Rav, the extra precaution concerns neglect of a future condition. Compare Rav Naḥman, who dispenses with that precaution. For a future prohibition both rely on care. Read the challenge to Rav Yehuda with Rabbi Abba’s distinction. Assume the visit is after Passover but before the festival deadline. Liability conditional on benefit can coexist with an instruction to abstain. -/
namespace Talmud.AConditionOnTheOtherDay
open Catalog

def paragraph4 : List String := ["אלא", "דאמר", "קונם", "עיני", "בשינה", "למחר", "אם", "אישן", "היום", "הא", "אמרת", "כל", "באיסוריה", "מזדהר"]
def paragraph12 : List String := ["אימא", "סיפא", "אחר", "הפסח", "בבל", "יחל", "דברו", "ואי", "דלא", "איתהני", "לפני", "הפסח", "מי", "איכא", "בל", "יחל", "אלא", "פשיטא", "דאיתהני", "אלמא", "מיתהני"]
def context14bp7 : List String := ["גמ׳", "איתמר", "קונם", "עיני", "בשינה", "היום", "אם", "אישן", "למחר", "אמר", "רב", "יהודה", "אמר", "רב", "אל", "יישן", "היום", "שמא", "יישן", "למחר", "ורב", "נחמן", "אמר", "יישן", "היום", "ולא", "חיישינן", "שמא", "יישן", "למחר", "ומודה", "רב", "יהודה", "באומר", "קונם", "עיני", "בשינה", "למחר", "אם", "אישן", "היום", "שישן", "היום"]
def context15ap1 : List String := ["כי", "לא", "מזדהיר", "בתנאה", "אבל", "באיסוריה", "מזדהר"]
def context15ap11 : List String := ["אמר", "רבי", "אבא", "הלכה", "לפני", "הפסח", "אסורה", "ולוקה", "לא", "הלכה", "אסורה", "בעלמא"]
def context15ap9 : List String := ["תנן", "שאת", "נהנית", "לי", "עד", "הפסח", "אם", "תלכי", "לבית", "אביך", "עד", "החג", "הלכה", "לפני", "הפסח", "אסורה", "בהנאתו", "עד", "הפסח"]
def context15bp1 : List String := ["ותיובתא", "דרב", "יהודה"]
def context15bp2 : List String := ["כי", "קתני", "דאי", "איתהני", "הרי", "זה", "בבל", "יחל", "דברו"]
def words : List String := paragraph4 ++ paragraph12

def avoidNow (strict laterCondition : Bool) := strict && laterCondition
def violation (earlier later : Bool) := earlier && later

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context14bp7.drop 10).take 3 = ["רב", "יהודה", "אמר"]) else
  if p = «rav» then decide ((context14bp7.drop 13).take 4 = ["רב", "אל", "יישן", "היום"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context14bp7.drop 20).take 5 = ["ורב", "נחמן", "אמר", "יישן", "היום"]) else
  if p = «rabbi-abba» then decide ((context15ap11.drop 0).take 3 = ["אמר", "רבי", "אבא"]) else
  false

theorem trigger (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context15ap1.drop 4).take 3 = ["אבל", "באיסוריה", "מזדהר"] ∧
     (words.drop 2).take 7 = ["קונם", "עיני", "בשינה", "למחר", "אם", "אישן", "היום"]) ∧
    (avoidNow true c ≠ avoidNow false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem visit (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-abba» = true ∧
     (context15ap9.drop 1).take 11 = ["שאת", "נהנית", "לי", "עד", "הפסח", "אם", "תלכי", "לבית", "אביך", "עד", "החג"] ∧
     (context15bp1.drop 0).take 3 = ["ותיובתא", "דרב", "יהודה"] ∧
     (context15bp2.drop 2).take 2 = ["דאי", "איתהני"] ∧
     (words.drop 16).take 5 = ["אחר", "הפסח", "בבל", "יחל", "דברו"]) ∧
    (violation b true = true ↔ b = true ∧ avoidNow true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AConditionOnTheOtherDay
