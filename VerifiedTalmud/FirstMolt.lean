import VerifiedTalmud.Catalog
/-! 58a:3. Asked. Grown. -/
namespace Talmud.FirstMolt
open Catalog

def words : List String := ["ולישני", "ליה", "בשיחלא", "קמא", "אם", "כן", "גדלה", "גמרה", "מיבעי", "ליה"]

abbrev completed4190 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ולישני", "ליה", "בשיחלא", "קמא"]) ∧
    (completed4190 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 6 = ["אם", "כן", "גדלה", "גמרה", "מיבעי", "ליה"]) ∧
    (completed4190 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstMolt
