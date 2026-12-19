import VerifiedTalmud.Catalog
/-! 12a:1. Cities. Villages. -/
namespace Talmud.CitiesAndVillages
open Catalog

def words : List String := ["והא", "דכרכים", "והא", "דכפרים"]

abbrev resolved5446 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["והא", "דכרכים"]) ∧
    (resolved5446 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["והא", "דכפרים"]) ∧
    (resolved5446 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CitiesAndVillages
