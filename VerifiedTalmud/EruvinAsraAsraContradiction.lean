import VerifiedTalmud.Catalog
/-! 13a:15. Prohibition. Difficult. -/
namespace Talmud.EruvinAsraAsraContradiction
open Catalog

def words : List String := ["אלא", "אסרה", "אאסרה", "קשיא", "קשיא"]

abbrev difficult4665 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["אלא", "אסרה", "אאסרה"]) ∧
    (difficult4665 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["קשיא", "קשיא"]) ∧
    (difficult4665 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EruvinAsraAsraContradiction
