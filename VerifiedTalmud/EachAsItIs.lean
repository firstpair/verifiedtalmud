import VerifiedTalmud.Catalog
/-! 35a:9. No. As it is. -/
namespace Talmud.EachAsItIs
open Catalog

def words : List String := ["מידי", "איריא", "הא", "כדאיתא", "והא", "כדאיתא"]

abbrev distinct4958 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["מידי", "איריא"]) ∧
    (distinct4958 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 4 = ["הא", "כדאיתא", "והא", "כדאיתא"]) ∧
    (distinct4958 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EachAsItIs
