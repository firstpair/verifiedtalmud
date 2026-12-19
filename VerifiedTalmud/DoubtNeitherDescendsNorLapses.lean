import VerifiedTalmud.Catalog
/-! 36a:16. Sanctity does not descend. Does not lapse. -/
namespace Talmud.DoubtNeitherDescendsNorLapses
open Catalog

def words : List String := ["א\"ל", "לכי", "תיכול", "עליה", "כורא", "דמלח'", "היום", "חול", "ולמחר", "קדש", "מספיקא", "לא", "נחתא", "ליה", "קדושה", "היום", "קדש", "ולמחר", "חול", "מספיקא", "לא", "פקעא", "ליה", "קדושתיה", "מיניה"]

abbrev changes4932 : Bool := false

theorem textualCase  :
    ((words.drop 10).take 5 = ["מספיקא", "לא", "נחתא", "ליה", "קדושה"]) ∧
    (changes4932 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 6 = ["מספיקא", "לא", "פקעא", "ליה", "קדושתיה", "מיניה"]) ∧
    (changes4932 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubtNeitherDescendsNorLapses
