import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24a:10–11. It grazes until it develops a blemish, and then its price goes to voluntary offerings. Rabbi Kruspedai reports this in Rabbi Yoḥanan’s name for witnesses proved false. -/
namespace Talmud.GrazeUntilBlemished
open Catalog

def paragraph10 : List String := ["רבי", "יוחנן", "אמר", "ירעה", "עד", "שיסתאב", "וימכר", "ויפלו", "דמיו", "לנדבה", "ורבי", "יוחנן", "נדמייה", "למנחת", "קנאות", "לא", "דמי", "מנחת", "קנאות", "לא", "לכפרה", "קאתייא", "אלא", "לברר", "עון", "אבל", "אשם", "תלוי", "דלכפרה", "אתי", "מתוך", "שלבו", "נוקפו", "גומר", "ומקדישו"]
def paragraph11 : List String := ["אמר", "רבי", "כרוספדאי", "אמר", "ר'", "יוחנן", "שור", "הנסקל", "שהוזמו", "עדיו", "כל", "המחזיק", "בו", "זכה", "בו"]

def words : List String := paragraph10 ++ paragraph11
abbrev ownerless (witnessesRefuted : Bool) := witnessesRefuted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rabbi-kruspedai» then decide ((words.drop 37).take 1 = ["כרוספדאי"]) else
  false

theorem textualCase (sold blemished : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-kruspedai» = true ∧
     (words.drop 3).take 7 = ["ירעה", "עד", "שיסתאב", "וימכר", "ויפלו", "דמיו", "לנדבה"]) ∧
    ((sold = blemished) → (sold = true ↔ blemished = true)) := by
  refine ⟨by decide, ?_⟩
  cases sold <;> cases blemished <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-kruspedai» = true ∧
     (words.drop 41).take 9 = ["שור", "הנסקל", "שהוזמו", "עדיו", "כל", "המחזיק", "בו", "זכה", "בו"]) ∧
    (ownerless r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.GrazeUntilBlemished
