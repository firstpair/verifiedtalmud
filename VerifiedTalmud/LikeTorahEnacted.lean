import VerifiedTalmud.Catalog
/-! 65a:1. Torah. Like Torah. -/
namespace Talmud.LikeTorahEnacted
open Catalog

def words : List String := ["כעין", "דאורייתא", "תקון"]

abbrev like5552 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["כעין"]) ∧
    (like5552 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["דאורייתא", "תקון"]) ∧
    (like5552 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeTorahEnacted
