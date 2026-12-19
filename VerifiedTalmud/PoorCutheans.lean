import VerifiedTalmud.Catalog
/-! 30b:1. Yes. Poor Cutheans. -/
namespace Talmud.PoorCutheans
open Catalog

def words : List String := ["איכא", "בינייהו", "עניי", "כותיים"]

abbrev differs4700 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["איכא", "בינייהו"]) ∧
    (differs4700 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["עניי", "כותיים"]) ∧
    (differs4700 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PoorCutheans
