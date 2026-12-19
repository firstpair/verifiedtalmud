import VerifiedTalmud.Catalog
/-! 25b:6. Taught. They kill without care. -/
namespace Talmud.GentileCourtExecutes
open Catalog

def words : List String := ["והא", "לסטים", "קתני", "שנתפס", "ע\"י", "לסטיות", "והא", "יצא", "ליהרג", "קתני", "בי", "דינא", "דעובדי", "כוכבים", "דלא", "דייקי", "וקטלי:"]

abbrev careful3672 (gentileCourt : Bool) : Bool := !gentileCourt

theorem textualCase  :
    ((words.drop 0).take 3 = ["והא", "לסטים", "קתני"]) ∧
    (careful3672 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["בי", "דינא", "דעובדי", "כוכבים", "דלא", "דייקי", "וקטלי:"]) ∧
    (careful3672 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileCourtExecutes
