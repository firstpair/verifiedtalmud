import VerifiedTalmud.Catalog
/-! 46b:18. A man sold himself to gladiators. Rabbi Ammi. -/
namespace Talmud.SoldHimselfToGladiators
open Catalog

def words : List String := ["ההוא", "גברא", "דזבין", "נפשיה", "ללודאי", "אתא", "לקמיה", "דרבי", "אמי", "אמר", "ליה"]

abbrev askedAmmi3520 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 7).take 2 = ["דרבי", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 0).take 5 = ["ההוא", "גברא", "דזבין", "נפשיה", "ללודאי"]) ∧
    (askedAmmi3520 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 5).take 6 = ["אתא", "לקמיה", "דרבי", "אמי", "אמר", "ליה"]) ∧
    (askedAmmi3520 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoldHimselfToGladiators
