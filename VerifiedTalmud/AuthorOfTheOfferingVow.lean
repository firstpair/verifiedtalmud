import VerifiedTalmud.Catalog
/-! 16a:1. A true flag means the two wordings of the vow are ruled differently. The same function is applied to a ruling that treats both wordings alike. -/
namespace Talmud.AuthorOfTheOfferingVow
open Catalog

def words : List String := ["גמ׳", "מני", "מתניתין", "רבי", "מאיר", "היא", "דאי", "רבי", "יהודה", "לא", "שני", "ליה", "קרבן", "ולא", "שני", "ליה", "הקרבן"]

def author (distinguishesWording : Bool) : Person := if distinguishesWording then «rabbi-meir» else «rabbi-yehudah-b-ilai»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 5 = ["מני", "מתניתין", "רבי", "מאיר", "היא"]) ∧
    (author true = «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 8 = ["לא", "שני", "ליה", "קרבן", "ולא", "שני", "ליה", "הקרבן"]) ∧
    (author false = «rabbi-yehudah-b-ilai») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AuthorOfTheOfferingVow
