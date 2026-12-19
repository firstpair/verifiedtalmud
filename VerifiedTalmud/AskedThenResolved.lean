import VerifiedTalmud.Catalog
/-! 83b:24. Asking. Resolved. -/
namespace Talmud.AskedThenResolved
open Catalog

def words : List String := ["בתר", "דבעיא", "הדר", "פשטה"]

abbrev resolved5156 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["בתר", "דבעיא"]) ∧
    (resolved5156 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["הדר", "פשטה"]) ∧
    (resolved5156 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AskedThenResolved
