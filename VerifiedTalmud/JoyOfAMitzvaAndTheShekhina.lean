import VerifiedTalmud.Catalog
/-! 30b:4–5. One pair on vexation and laughter, one on mirth: two. The flags mark joy and its being the joy of a mitzva. Neither sadness nor idle joy; only the joy of a mitzva. Rav Yehuda says the same of a matter of halakha, Rava of a good dream. -/
namespace Talmud.JoyOfAMitzvaAndTheShekhina
open Catalog

def paragraph4 : List String := ["ומאי", "דבריו", "סותרין", "זה", "את", "זה", "כתיב", "(קהלת", "ז,", "ג)", "טוב", "כעס", "משחוק", "וכתיב", "(קהלת", "ב,", "ב)", "לשחוק", "אמרתי", "מהלל", "כתיב", "(קהלת", "ח,", "טו)", "ושבחתי", "אני", "את", "השמחה", "וכתיב", "(קהלת", "ב,", "ב)", "ולשמחה", "מה", "זה", "עושה", "לא", "קשיא", "טוב", "כעס", "משחוק", "טוב", "כעס", "שכועס", "הקב\"ה", "על", "הצדיקים", "בעוה\"ז", "משחוק", "שמשחק", "הקב\"ה", "על", "הרשעים", "בעולם", "הזה", "ולשחוק", "אמרתי", "מהלל", "זה", "שחוק", "שמשחק", "הקב\"ה", "עם", "הצדיקים", "בעולם", "הבא"]
def paragraph5 : List String := ["ושבחתי", "אני", "את", "השמחה", "שמחה", "של", "מצוה", "ולשמחה", "מה", "זה", "עושה", "זו", "שמחה", "שאינה", "של", "מצוה", "ללמדך", "שאין", "שכינה", "שורה", "לא", "מתוך", "עצבות", "ולא", "מתוך", "עצלות", "ולא", "מתוך", "שחוק", "ולא", "מתוך", "קלות", "ראש", "ולא", "מתוך", "שיחה", "ולא", "מתוך", "דברים", "בטלים", "אלא", "מתוך", "דבר", "שמחה", "של", "מצוה", "שנאמר", "(מלכים", "ב", "ג,", "טו)", "ועתה", "קחו", "לי", "מנגן", "והיה", "כנגן", "המנגן", "ותהי", "עליו", "יד", "ה'", "אמר", "רב", "יהודה", "וכן", "לדבר", "הלכה", "אמר", "רבא", "וכן", "לחלום", "טוב"]

def words : List String := paragraph4 ++ paragraph5
abbrev contradictions (anger joy : Nat) : Nat := anger + joy
abbrev shekhinaRests (joy mitzva : Bool) : Bool := joy && mitzva

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 128).take 4 = ["אמר", "רב", "יהודה", "וכן"]) else
  if p = «rava» then decide ((words.drop 134).take 3 = ["אמר", "רבא", "וכן"]) else
  false

theorem textualCase (a j : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 4 = ["טוב", "כעס", "משחוק", "וכתיב"]) ∧
    (a = 1 → j = 1 → contradictions a j = 2) := by
  refine ⟨by decide, ?_⟩
  unfold contradictions
  omega

theorem consequence (j m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 106).take 6 = ["אלא", "מתוך", "דבר", "שמחה", "של", "מצוה"]) ∧
    (shekhinaRests j m = true ↔ j = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases m <;> decide

end Talmud.JoyOfAMitzvaAndTheShekhina
