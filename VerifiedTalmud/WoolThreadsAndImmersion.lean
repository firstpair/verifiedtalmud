import VerifiedTalmud.Catalog
/-! 57a:6–7. The mishna gives the reason why a woman may not go out on Shabbat in wool or linen threads. Since on weekdays she must loosen them to immerse, on Shabbat she might remove them and carry them. -/
namespace Talmud.WoolThreadsAndImmersion
open Catalog

def paragraph6 : List String := ["גמ׳", "טבילה", "מאן", "דכר", "שמה"]
def paragraph7 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "אמר", "רבה", "בר", "אבוה", "מה", "טעם", "קאמר", "מה", "טעם", "לא", "תצא", "אשה", "לא", "בחוטי", "צמר", "ולא", "בחוטי", "פשתן", "מפני", "שאמרו", "חכמים", "בחול", "לא", "תטבול", "בהן", "עד", "שתרפם", "וכיון", "דבחול", "לא", "תטבול", "בהן", "עד", "שתרפם", "בשבת", "לא", "תצא", "דילמא", "מיתרמי", "לה", "טבילה", "של", "מצוה", "ושריא", "להו", "ואתי", "לאתויינהו", "ד'", "אמות", "ברה\"ר"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayGoOut (threadsInHair shabbat : Bool) := !(threadsInHair && shabbat)
abbrev forbiddenOnShabbat (mustLoosen mightCarry : Bool) := mustLoosen && mightCarry

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 7).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 11).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 17).take 11 = ["מה", "טעם", "לא", "תצא", "אשה", "לא", "בחוטי", "צמר", "ולא", "בחוטי", "פשתן"]) ∧
    (mayGoOut true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 37).take 10 = ["וכיון", "דבחול", "לא", "תטבול", "בהן", "עד", "שתרפם", "בשבת", "לא", "תצא"]) ∧
    (forbiddenOnShabbat true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WoolThreadsAndImmersion
