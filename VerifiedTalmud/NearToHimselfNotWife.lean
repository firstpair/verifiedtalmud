import VerifiedTalmud.Catalog
/-! 10a:2. Yes. Not near. -/
namespace Talmud.NearToHimselfNotWife
open Catalog

def words : List String := ["מאי", "קא", "משמע", "לן", "דמפלגינן", "בדיבורא", "היינו", "הך", "מהו", "דתימא", "אדם", "קרוב", "אצל", "עצמו", "אמרינן", "אצל", "אשתו", "לא", "אמרינן", "קא", "משמע", "לן"]

abbrev divided4838 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 2 = ["דמפלגינן", "בדיבורא"]) ∧
    (divided4838 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 9 = ["אדם", "קרוב", "אצל", "עצמו", "אמרינן", "אצל", "אשתו", "לא", "אמרינן"]) ∧
    (divided4838 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NearToHimselfNotWife
