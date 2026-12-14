import VerifiedTalmud.Catalog
/-! 9a:5–6. The flags record that a teaching is written in the Writings and that it is alluded to in the Torah. The verse recited by Reish Lakish’s child is from Proverbs. Only something written in the Writings with no allusion in the Torah. The child answers by citing Genesis. -/
namespace Talmud.WritingsHintedInTorah
open Catalog

def paragraph5 : List String := ["ותו", "אשכחיה", "ר'", "יוחנן", "לינוקיה", "דריש", "לקיש", "דיתיב", "ואמר", "(משלי", "יט,", "ג)", "אולת", "אדם", "תסלף", "דרכו", "ועל", "ה'", "יזעף", "לבו"]
def paragraph6 : List String := ["יתיב", "רבי", "יוחנן", "וקא", "מתמה", "אמר", "מי", "איכא", "מידי", "דכתיבי", "בכתובי", "דלא", "רמיזי", "באורייתא", "א\"ל", "אטו", "הא", "מי", "לא", "רמיזי", "והכתיב", "(בראשית", "מב,", "כח)", "ויצא", "לבם", "ויחרדו", "איש", "אל", "אחיו", "לאמר", "מה", "זאת", "עשה", "אלהים", "לנו"]

def words : List String := paragraph5 ++ paragraph6
abbrev hinted (inWritings inTorah : Bool) := !inWritings || inTorah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 1 = ["לקיש"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 4 = ["אולת", "אדם", "תסלף", "דרכו"]) ∧
    (hinted true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (w t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 8 = ["מי", "איכא", "מידי", "דכתיבי", "בכתובי", "דלא", "רמיזי", "באורייתא"]) ∧
    (hinted w t = false ↔ w = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

end Talmud.WritingsHintedInTorah
