import VerifiedTalmud.Catalog
/-! 16a:7. Asked. This too. -/
namespace Talmud.CountThisToo
open Catalog

def words : List String := ["ואם", "איתא", "ליחשוב", "נמי", "האי"]

abbrev count4747 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ואם", "איתא"]) ∧
    (count4747 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["ליחשוב", "נמי", "האי"]) ∧
    (count4747 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountThisToo
