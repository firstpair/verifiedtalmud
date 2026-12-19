import VerifiedTalmud.Catalog
/-! 26a:21. An objection. Yes. -/
namespace Talmud.ButThereIs
open Catalog

def words : List String := ["והאיכא"]

abbrev objection3789 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["והאיכא"]) ∧
    (objection3789 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["והאיכא"]) ∧
    (objection3789 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ButThereIs
