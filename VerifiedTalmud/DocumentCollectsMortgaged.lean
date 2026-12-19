import VerifiedTalmud.Catalog
/-! 175a:10. The flag says whether by document. Free only. -/
namespace Talmud.DocumentCollectsMortgaged
open Catalog

def words : List String := ["מתני׳", "המלוה", "את", "חבירו", "בשטר", "גובה", "מנכסים", "משועבדים", "על", "ידי", "עדים", "גובין", "מנכסים", "בני", "חורין"]

abbrev mortgaged5655 (document : Bool) : Bool := document

theorem textualCase  :
    ((words.drop 1).take 7 = ["המלוה", "את", "חבירו", "בשטר", "גובה", "מנכסים", "משועבדים"]) ∧
    (mortgaged5655 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 7 = ["על", "ידי", "עדים", "גובין", "מנכסים", "בני", "חורין"]) ∧
    (mortgaged5655 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DocumentCollectsMortgaged
