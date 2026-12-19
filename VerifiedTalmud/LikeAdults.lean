import VerifiedTalmud.Catalog
/-! 67b:1. Adults. As adults. -/
namespace Talmud.LikeAdults
open Catalog

def words : List String := ["כגדולים"]

abbrev adults4178 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["כגדולים"]) ∧
    (adults4178 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 1 = ["כגדולים"]) ∧
    (adults4178 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeAdults
