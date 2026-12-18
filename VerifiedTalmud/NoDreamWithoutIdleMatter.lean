import VerifiedTalmud.Catalog
/-! 8b:1. The flag says whether it is a dream. Every dream has idle matter. -/
namespace Talmud.NoDreamWithoutIdleMatter
open Catalog

def words : List String := ["כך", "אי", "אפשר", "לחלום", "בלא", "דברים", "בטלים"]

abbrev allTrue3017 (dream : Bool) : Bool := !dream

theorem textualCase  :
    ((words.drop 0).take 4 = ["כך", "אי", "אפשר", "לחלום"]) ∧
    (allTrue3017 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["בלא", "דברים", "בטלים"]) ∧
    (allTrue3017 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDreamWithoutIdleMatter
