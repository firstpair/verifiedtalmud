import VerifiedTalmud.Catalog
/-! 105a:5, 105a:6–7. Use absence of a qualifying name for Rabbi Yehuda’s distinctive meal offering. Compare it with a hypothetical rule choosing the first item in any list. For the fine flour offering both indicators agree. The earlier question concerning a bull and Rabbi Elazar ben Azarya’s bird illustrates why a sign in the meal list need not govern a different list. -/
namespace Talmud.FirstAsAnIdentifyingSign
open Catalog

def paragraph5 : List String := ["אלא", "מאי", "מיוחדת", "שבמנחות", "דלית", "ליה", "שם", "לווי"]
def paragraph6 : List String := ["והא", "תנא", "הואיל", "ופתח", "בו", "הכתוב", "תחלה", "קאמר", "הכי", "קאמר", "איזהו", "מנחה", "מיוחדת", "שבמנחות", "דלית", "ליה", "שם", "לווי", "זו", "שפתח", "בו", "הכתוב", "תחלה"]
def paragraph7 : List String := ["פשיטא", "מנחת", "הסולת", "קאמר", "סימנא", "בעלמא:"]
def context105ap4 : List String := ["אלמה", "תנן", "הרי", "עלי", "עולה", "יביא", "כבש", "רבי", "אלעזר", "בן", "עזריה", "אומר", "תור", "או", "בן", "יונה", "ולא", "פליג", "רבי", "יהודה"]
def context104bp22 : List String := ["אלא", "מעתה", "האומר", "הרי", "עלי", "עולה", "יביא", "בן", "בקר", "הואיל", "ופתח", "בו", "הכתוב"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7

def specialMeal (extraName : Bool) := !extraName

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context105ap4.drop 16).take 4 = ["ולא", "פליג", "רבי", "יהודה"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((context105ap4.drop 7).take 4 = ["רבי", "אלעזר", "בן", "עזריה"]) else
  false

theorem qualifier (q first : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 7 = ["מאי", "מיוחדת", "שבמנחות", "דלית", "ליה", "שם", "לווי"]) ∧
    (specialMeal q ≠ first ↔ q = first) := by
  refine ⟨by decide, ?_⟩
  cases q <;> cases first <;> decide

theorem sign (q first : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (context104bp22.drop 6).take 7 = ["יביא", "בן", "בקר", "הואיל", "ופתח", "בו", "הכתוב"] ∧
     (words.drop 26).take 5 = ["זו", "שפתח", "בו", "הכתוב", "תחלה"] ∧
     (words.drop 32).take 5 = ["מנחת", "הסולת", "קאמר", "סימנא", "בעלמא:"]) ∧
    (specialMeal q = first ↔ (q = false ∧ first = true) ∨ (q = true ∧ first = false)) := by
  refine ⟨by decide, ?_⟩
  cases q <;> cases first <;> decide

end Talmud.FirstAsAnIdentifyingSign
