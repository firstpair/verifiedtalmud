import VerifiedTalmud.Catalog
/-! 28b:13. The objection reads Rabbi Yehuda’s formulation as including leaven belonging to a gentile. Compare only the scope of that formulation. The final three words introduce Rabbi Shimon conditionally. The argument concerning that alternative continues beyond this page. -/
namespace Talmud.TheUnqualifiedLeavenObjection
open Catalog

def words : List String := ["מני", "מתניתין", "אי", "רבי", "יהודה", "חמץ", "סתמא", "קאמר", "אפילו", "דנכרי", "ואי", "רבי", "שמעון"]

abbrev within108 (qualified gentile : Bool) := !qualified || !gentile

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 8 = ["אי", "רבי", "יהודה", "חמץ", "סתמא", "קאמר", "אפילו", "דנכרי"]) ∧
    (within108 false g ≠ within108 true g ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 2 = ["אפילו", "דנכרי"] ∧
     (words.drop 10).take 3 = ["ואי", "רבי", "שמעון"]) ∧
    (words.reverse.take 3 = (words.drop 10).reverse ∧ words.length = 13) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheUnqualifiedLeavenObjection
