import VerifiedTalmud.Catalog
/-! 36b:1. Yes. Yes. -/
namespace Talmud.HeWouldBeLiable
open Catalog

def words : List String := ["יהא", "חייב"]

abbrev liable3936 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["יהא"]) ∧
    (liable3936 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["חייב"]) ∧
    (liable3936 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeWouldBeLiable
