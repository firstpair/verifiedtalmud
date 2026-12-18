import VerifiedTalmud.Catalog
/-! 82b:1. The flag says whether the blood was lost. Where burning is derived. -/
namespace Talmud.BloodSpilledMustBeBurned
open Catalog

def words : List String := ["נשפך", "דמה", "יצא", "דמה", "חוץ", "לקלעים", "דקיימא", "לן", "בשריפה", "מנלן"]

abbrev burned2849 (bloodLost : Bool) : Bool := bloodLost

theorem textualCase  :
    ((words.drop 0).take 6 = ["נשפך", "דמה", "יצא", "דמה", "חוץ", "לקלעים"]) ∧
    (burned2849 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["דקיימא", "לן", "בשריפה", "מנלן"]) ∧
    (burned2849 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodSpilledMustBeBurned
