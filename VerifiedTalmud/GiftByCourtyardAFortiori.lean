import VerifiedTalmud.Catalog
/-! 11b:10–11. The flag records that she stands beside her house or courtyard. Rav Sheshet son of Rav Idi applies the same condition to a gift. Rav Ashi’s different answer begins in the next paragraph. -/
namespace Talmud.GiftByCourtyardAFortiori
open Catalog

def paragraph10 : List String := ["מתקיף", "לה", "רב", "ששת", "בריה", "דרב", "אידי", "ולאו", "קל", "וחומר", "הוא", "ומה", "גט", "דאיתיה", "בעל", "כרחה", "אי", "עומדת", "בצד", "ביתה", "ובצד", "חצרה", "אין", "אי", "לא", "לא", "מתנה", "דמדעתיה", "לא", "כל", "שכן"]
def paragraph11 : List String := ["אלא", "אמר", "רב", "אשי"]

def words : List String := paragraph10 ++ paragraph11
abbrev acquires (beside : Bool) := beside

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet-b-rav-idi» then decide ((words.drop 3).take 4 = ["ששת", "בריה", "דרב", "אידי"]) else
  if p = «rav-ashi» then decide ((words.drop 33).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-sheshet-b-rav-idi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 16).take 10 = ["אי", "עומדת", "בצד", "ביתה", "ובצד", "חצרה", "אין", "אי", "לא", "לא"]) ∧
    (acquires b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-sheshet-b-rav-idi» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 26).take 5 = ["מתנה", "דמדעתיה", "לא", "כל", "שכן"]) ∧
    (acquires false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftByCourtyardAFortiori
