import VerifiedTalmud.Catalog
/-! 42a:18. The flag marks blood dislodged on the way down to immersion, as opposed to the way up. The result differs exactly with the direction of travel. -/
namespace Talmud.DescentAndAscentBlood
open Catalog

def words : List String := ["וכי", "הא", "דאמר", "רבי", "זירא", "א\"ר", "חייא", "בר", "אשי", "אמר", "רב", "יולדת", "שירדה", "לטבול", "מטומאה", "לטהרה", "ונעקר", "ממנה", "דם", "בירידה", "טמאה", "בעלייה", "טהורה"]

abbrev impure (descending : Bool) := descending

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 4).take 1 = ["זירא"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 6).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "יולדת"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 4 = ["בירידה", "טמאה", "בעלייה", "טהורה"]) ∧
    (impure d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 3 = ["ונעקר", "ממנה", "דם"]) ∧
    (impure a ≠ impure b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DescentAndAscentBlood
