import VerifiedTalmud.Catalog
/-! 72b:1. Father on son. Son on father. -/
namespace Talmud.FatherOnSonSonOnFather
open Catalog

def words : List String := ["כאן", "באב", "על", "הבן", "כאן", "בבן", "על", "האב"]

abbrev cases4024 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 4 = ["כאן", "באב", "על", "הבן"]) ∧
    (cases4024 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["כאן", "בבן", "על", "האב"]) ∧
    (cases4024 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatherOnSonSonOnFather
