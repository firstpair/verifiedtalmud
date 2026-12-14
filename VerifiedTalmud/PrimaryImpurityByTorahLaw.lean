import VerifiedTalmud.Catalog
/-! 14b:12. The suggestion is that he holds a primary source impure by Torah law; the second flag marks a secondary degree. By Torah law it is entirely pure; only the rabbis impose impurity on it. -/
namespace Talmud.PrimaryImpurityByTorahLaw
open Catalog

def words : List String := ["נימא", "קסבר", "רבי", "מאיר", "מתניתין", "באב", "הטומאה", "דאורייתא", "וולד", "הטומאה", "דרבנן", "דמדאורייתא", "טהור", "מעליא"]

abbrev torahImpure (primarySource secondDegree : Bool) := primarySource

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 3 = ["קסבר", "רבי", "מאיר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 3 = ["באב", "הטומאה", "דאורייתא"]) ∧
    (torahImpure true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 3 = ["דמדאורייתא", "טהור", "מעליא"]) ∧
    (torahImpure false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PrimaryImpurityByTorahLaw
