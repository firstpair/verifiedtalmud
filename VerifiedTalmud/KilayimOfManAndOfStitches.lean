import VerifiedTalmud.Catalog
/-! 54a:17–18. A man may plough and pull with any animal; the prohibition needs two animals of different kinds, which the first flag marks. A single stitch does not join two pieces; two stitches do. -/
namespace Talmud.KilayimOfManAndOfStitches
open Catalog

def paragraph17 : List String := ["אבל", "מכניס:", "אמר", "רב", "אשי", "לא", "שנו", "אלא", "לענין", "כלאים", "כלאים", "דמאי", "אילימא", "כלאים", "דאדם", "והתנן", "אדם", "מותר", "עם", "כולם", "לחרוש", "ולמשוך"]
def paragraph18 : List String := ["אלא", "כלאים", "דחבלים", "והתניא", "התוכף", "תכיפה", "אחת", "אינה", "חיבור"]

def words : List String := paragraph17 ++ paragraph18
abbrev kilayimPlowing (bothAnimals differentKinds : Bool) := bothAnimals && differentKinds
abbrev joined (stitches : Nat) : Bool := decide (2 ≤ stitches)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 16).take 6 = ["אדם", "מותר", "עם", "כולם", "לחרוש", "ולמשוך"]) ∧
    (kilayimPlowing false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 26).take 5 = ["התוכף", "תכיפה", "אחת", "אינה", "חיבור"]) ∧
    (joined 1 = false ∧ joined 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KilayimOfManAndOfStitches
