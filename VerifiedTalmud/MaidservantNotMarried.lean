import VerifiedTalmud.Catalog
/-! 19a:6. Fit. Not liable. -/
namespace Talmud.MaidservantNotMarried
open Catalog

def words : List String := ["דמדאורייתא", "חזיא", "ליה", "מהו", "דתימא", "כיון", "דמדאורייתא", "חזיא", "ליה", "וביאתו", "ביאה", "הבא", "עליה", "מתחייב", "באשת", "איש", "קמ\"ל"]

abbrev liable4940 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["דמדאורייתא", "חזיא", "ליה"]) ∧
    (liable4940 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["הבא", "עליה", "מתחייב", "באשת", "איש", "קמ\"ל"]) ∧
    (liable4940 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaidservantNotMarried
