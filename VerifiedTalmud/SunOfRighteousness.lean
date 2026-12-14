import VerifiedTalmud.Catalog
/-! 8b:5–6. Abaye infers a healing property of sunlight from the verse about those who fear the Name. A true flag marks the righteous. The wicked are judged by the same sun. -/
namespace Talmud.SunOfRighteousness
open Catalog

def paragraph5 : List String := ["אמר", "רבי", "שמעון", "בר", "זביד", "אמר", "רב", "יצחק", "בר", "טבלא", "אמר", "רבי", "חייא", "אריכא", "דבי", "רבי", "אחא", "אמר", "רבי", "זירא", "אמר", "רבי", "אלעזר", "אמר", "רבי", "חנינא", "אמר", "רבי", "מיאשה", "משמיה", "דרבי", "יהודה", "בר", "אילעאי", "מאי", "דכתיב", "וזרחה", "לכם", "יראי", "שמי", "(שמש", "צדקה", "וגו')", "אלו", "בני", "אדם", "שהן", "יראין", "להוציא", "שם", "שמים", "לבטלה", "שמש", "צדקה", "ומרפא", "אמר", "אביי", "שמע", "מינה", "חירגא", "דיומא", "מסי"]
def paragraph6 : List String := ["ופליגא", "דרבי", "שמעון", "בן", "לקיש", "דאמר", "אין", "גיהנם", "לעולם", "הבא", "לא", "הקדוש", "ברוך", "הוא", "מוציא", "חמה", "מנרתיקה", "צדיקים", "מתרפאין", "בה", "ורשעים", "נידונין", "בה", "שנאמר", "וזרחה", "לכם", "יראי", "שמי", "שמש", "וגו'", "ולא", "עוד", "אלא", "שמתעדנין", "בה", "שנאמר", "ויצאתם", "ופשתם", "כעגלי", "מרבק"]

def words : List String := paragraph5 ++ paragraph6
abbrev healed (righteous : Bool) := righteous

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 56).take 1 = ["אביי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 64).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 31).take 3 = ["יהודה", "בר", "אילעאי"]) else
  if p = «rav-zera» then decide ((words.drop 19).take 1 = ["זירא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 59).take 3 = ["חירגא", "דיומא", "מסי"]) ∧
    (r = true → healed r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 79).take 6 = ["צדיקים", "מתרפאין", "בה", "ורשעים", "נידונין", "בה"]) ∧
    (healed a ≠ healed b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SunOfRighteousness
