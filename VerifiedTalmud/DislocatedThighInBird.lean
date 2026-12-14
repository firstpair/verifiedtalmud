import VerifiedTalmud.Catalog
/-! 57b:1–2. The flag is a placeholder for the bird in question. The report gives one answer. A true flag marks a cut above the joint. Rav extends the rule to birds. -/
namespace Talmud.DislocatedThighInBird
open Catalog

def paragraph1 : List String := ["הוה", "לן", "פתחון", "פה", "קמיה", "דרב", "הונא", "ושאילניה", "ואמר", "לן", "שמוטת", "ירך", "בעוף", "כשירה"]
def paragraph2 : List String := ["ואשכחתיה", "נמי", "לרבי", "ירמיה", "בר", "אבא", "דיתיב", "וקא", "בדיק", "בצומת", "הגידין", "ואקשי", "ליה", "לא", "סבר", "לה", "מר", "הא", "דאמר", "רב", "הונא", "אמר", "רב", "שמוטת", "ירך", "בעוף", "כשרה", "א\"ל", "אנא", "מתניתין", "ידענא", "בהמה", "שנחתכו", "רגליה", "מן", "הארכובה", "ולמטה", "כשרה", "מן", "הארכובה", "ולמעלה", "פסולה", "וכן", "שניטל", "צומת", "הגידין", "ואמר", "רב", "עלה", "וכן", "בעוף"]

def words : List String := paragraph1 ++ paragraph2
abbrev hunaFit (_bird : Bool) := true
abbrev fit (above : Bool) := !above

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 6).take 1 = ["הונא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 17).take 3 = ["ירמיה", "בר", "אבא"]) else
  if p = «rav» then decide ((words.drop 60).take 3 = ["ואמר", "רב", "עלה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 4 = ["שמוטת", "ירך", "בעוף", "כשירה"]) ∧
    (hunaFit b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 48).take 8 = ["מן", "הארכובה", "ולמטה", "כשרה", "מן", "הארכובה", "ולמעלה", "פסולה"]) ∧
    (fit a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DislocatedThighInBird
