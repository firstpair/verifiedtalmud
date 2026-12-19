import VerifiedTalmud.Catalog
/-! 61a:11. First intercourse. Second. -/
namespace Talmud.FirstIntercourseDecree
open Catalog

def words : List String := ["גזירה", "ביאה", "ראשונה", "אטו", "ביאה", "שניה:"]

abbrev decree4977 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["גזירה", "ביאה", "ראשונה"]) ∧
    (decree4977 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["אטו", "ביאה", "שניה:"]) ∧
    (decree4977 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstIntercourseDecree
