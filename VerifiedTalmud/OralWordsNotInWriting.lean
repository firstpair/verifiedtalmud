import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 14b:2–3. The second flag marks study from written halakhot. Oral words may not be said from writing and written words may not be said by heart. -/
namespace Talmud.OralWordsNotInWriting
open Catalog

def paragraph2 : List String := ["ואי", "הוה", "ליה", "איגרתא", "מי", "אפשר", "למישלחא", "והא", "אמר", "רבי", "אבא", "בריה", "דרבי", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "כותבי", "הלכות", "כשורף", "התורה", "והלמד", "מהן", "אינו", "נוטל", "שכר"]
def paragraph3 : List String := ["דרש", "ר'", "יהודה", "בר", "נחמני", "מתורגמניה", "דר\"ל", "כתוב", "אחד", "אומר", "(שמות", "לד,", "כז)", "כתוב", "לך", "את", "הדברים", "האלה", "וכתוב", "אחד", "אומר", "(שמות", "לד,", "כז)", "כי", "על", "פי", "הדברים", "האלה", "לומר", "לך", "דברים", "שעל", "פה", "אי", "אתה", "רשאי", "לאומרן", "בכתב", "ושבכתב", "אי", "אתה", "רשאי", "לאומרן", "על", "פה"]

def words : List String := paragraph2 ++ paragraph3
abbrev rewarded (studies fromWrittenHalakhot : Bool) := studies && !fromWrittenHalakhot
abbrev permitted (oralTeaching deliveredInWriting : Bool) := oralTeaching != deliveredInWriting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba-b-r-hiyya-b-abba» then decide ((words.drop 9).take 7 = ["רבי", "אבא", "בריה", "דרבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 2 = ["יוחנן", "כותבי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((paragraph2.drop 13).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yehuda-bar-nahmani-interpreter» then decide ((paragraph3.drop 2).take 3 = ["יהודה", "בר", "נחמני"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((paragraph3.drop 6).take 1 = ["דר\"ל"]) else
  false

theorem textualCase (w : Bool) :
    (participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-yehuda-bar-nahmani-interpreter» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    ((inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 9 = ["כותבי", "הלכות", "כשורף", "התורה", "והלמד", "מהן", "אינו", "נוטל", "שכר"]) ∧
    (rewarded true w = true ↔ w = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (o w : Bool) :
    (participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-yehuda-bar-nahmani-interpreter» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    ((inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 58).take 8 = ["דברים", "שעל", "פה", "אי", "אתה", "רשאי", "לאומרן", "בכתב"]) ∧
    (permitted o w = true ↔ o ≠ w)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> cases w <;> decide

end Talmud.OralWordsNotInWriting
