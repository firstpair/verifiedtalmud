import VerifiedTalmud.Catalog
/-! 8a:1–3. The first flag marks Rabbi’s view, the second that the whole sin is unwitting. Rabbi requires the whole sin to be unwitting; the anointed priest’s sin needs a lapse in awareness of the matter as well. For the Rabbis “his unwitting sin” does not require the whole sin to be unwitting. -/
namespace Talmud.RabbiOnAllHisSinUnwitting
open Catalog

def paragraph1 : List String := ["ושוין", "שאין", "מביא", "אשם", "תלוי", "מנלן", "דכתיב", "(ויקרא", "ה,", "יח)", "וכפר", "[עליו]", "הכהן", "על", "שגגתו", "אשר", "שגג", "רבי", "סבר", "מי", "שכל", "חטאו", "בשגגה", "יצא", "זה", "שאין", "[כל]", "חטאו", "בשגגה", "אלא", "בהעלם", "דבר"]
def paragraph2 : List String := ["מידי", "כל", "כתיב", "אין", "דאם", "כן", "נכתוב", "על", "שגגתו", "למה", "לי", "אשר", "שגג", "הא", "קמ\"ל", "דעד", "דאיכא", "כל", "חטאו", "בשגגה", "(יצא", "משיח", "שאין", "כל", "חטאו", "בשגגה", "אלא", "בעבודת", "כוכבים", "ולא", "בשאר", "מצות", "אלא", "בהעלם", "דבר", "עם", "שגגת", "מעשה)"]
def paragraph3 : List String := ["ורבנן", "מי", "שחטאו", "בשגגה", "יצא", "משיח", "שאין", "חטאו", "בשגגה", "לא", "בעבודת", "כוכבים", "ולא", "בשאר", "מצות", "אלא", "בהעלם", "דבר", "עם", "שגגת", "מעשה:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev bringsOffering (rabbiView allUnwitting : Bool) : Bool := !rabbiView || allUnwitting

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 17).take 1 = ["רבי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 17).take 6 = ["רבי", "סבר", "מי", "שכל", "חטאו", "בשגגה"]) ∧
    (bringsOffering true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 70).take 4 = ["ורבנן", "מי", "שחטאו", "בשגגה"]) ∧
    (bringsOffering false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RabbiOnAllHisSinUnwitting
