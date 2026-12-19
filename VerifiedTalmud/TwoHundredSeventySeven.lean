import VerifiedTalmud.Catalog
/-! 18a:1. Two. Seventy-seven. -/
namespace Talmud.TwoHundredSeventySeven
open Catalog

def words : List String := ["מאתים", "ושבעים", "ושבעה"]

abbrev count5266 : Nat := 277

theorem textualCase  :
    ((words.drop 0).take 1 = ["מאתים"]) ∧
    (count5266 = 277) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["ושבעים", "ושבעה"]) ∧
    (count5266 = 277) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoHundredSeventySeven
