import VerifiedTalmud.Catalog
/-! 45a:5–6. True in the second position selects Yose HaGelili. Reish Lakish takes the mountain’s own permitted status as the point of comparison. His account treats the coating as distinct and forbidden for both speakers. -/
namespace Talmud.TheCoatingOfAWorshippedMountain
open Catalog

def paragraph5 : List String := ["גמ׳", "ורבי", "יוסי", "הגלילי", "היינו", "תנא", "קמא", "אמר", "רמי", "בר", "חמא", "אמר", "ריש", "לקיש", "צפוי", "הר", "כהר", "איכא", "בינייהו", "תנא", "קמא", "סבר", "צפוי", "הר", "אינו", "כהר", "ומיתסר", "ור'", "יוסי", "הגלילי", "סבר", "צפוי", "הר", "הרי", "הוא", "כהר"]
def paragraph6 : List String := ["רב", "ששת", "אמר", "דכולי", "עלמא", "צפוי", "הר", "אינו", "כהר"]

def words : List String := paragraph5 ++ paragraph6
abbrev coatingForbidden (sheshet galilean : Bool) := sheshet || !galilean

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 1).take 3 = ["ורבי", "יוסי", "הגלילי"]) else
  if p = «rami-b-hama» then decide ((words.drop 8).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 2 = ["ריש", "לקיש"]) else
  if p = «rav-sheshet» then decide ((words.drop 36).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 7).take 12 = ["אמר", "רמי", "בר", "חמא", "אמר", "ריש", "לקיש", "צפוי", "הר", "כהר", "איכא", "בינייהו"] ∧
     (words.drop 19).take 17 = ["תנא", "קמא", "סבר", "צפוי", "הר", "אינו", "כהר", "ומיתסר", "ור'", "יוסי", "הגלילי", "סבר", "צפוי", "הר", "הרי", "הוא", "כהר"]) ∧
    (coatingForbidden false g = false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 36).take 9 = ["רב", "ששת", "אמר", "דכולי", "עלמא", "צפוי", "הר", "אינו", "כהר"]) ∧
    (coatingForbidden true g ≠ coatingForbidden false g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheCoatingOfAWorshippedMountain
