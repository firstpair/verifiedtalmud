import VerifiedTalmud.Catalog
/-! 49a:8. Yes. No. -/
namespace Talmud.DerivedFromNo
open Catalog

def words : List String := ["נפקא", "להו", "מולא"]

abbrev derived5183 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["נפקא"]) ∧
    (derived5183 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["להו", "מולא"]) ∧
    (derived5183 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DerivedFromNo
