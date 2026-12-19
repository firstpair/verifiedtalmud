import VerifiedTalmud.Catalog
/-! 78b:5. Yes. Once. -/
namespace Talmud.AlreadyDisputedOnce
open Catalog

def words : List String := ["והא", "איפליגו", "בה", "חדא", "זימנא"]

abbrev once4833 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["והא", "איפליגו", "בה"]) ∧
    (once4833 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["חדא", "זימנא"]) ∧
    (once4833 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlreadyDisputedOnce
