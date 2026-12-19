import VerifiedTalmud.Catalog
/-! 17a:25. No. No. -/
namespace Talmud.NotOnTabletNorPaper
open Catalog

def words : List String := ["מתני׳", "אינו", "כותב", "לא", "על", "הלוח", "ולא", "על", "הנייר", "ולא", "על"]

abbrev writes4748 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 5 = ["אינו", "כותב", "לא", "על", "הלוח"]) ∧
    (writes4748 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["ולא", "על", "הנייר"]) ∧
    (writes4748 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotOnTabletNorPaper
