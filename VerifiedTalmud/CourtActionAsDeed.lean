import VerifiedTalmud.Catalog
/-! 17b:1. Nothing. Like a deed. -/
namespace Talmud.CourtActionAsDeed
open Catalog

def words : List String := ["לא", "אמר", "כלום", "מאי", "טעמא", "כל", "מעשה", "בית", "דין", "כמאן", "דנקיט", "שטרא", "בידיה", "דמי"]

abbrev deed5345 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["לא", "אמר", "כלום"]) ∧
    (deed5345 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 9 = ["כל", "מעשה", "בית", "דין", "כמאן", "דנקיט", "שטרא", "בידיה", "דמי"]) ∧
    (deed5345 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtActionAsDeed
