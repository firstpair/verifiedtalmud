import VerifiedTalmud.Catalog
/-! 22a:6. The flag says whether it rooted. Not rooted. -/
namespace Talmud.RootedPotDispute
open Catalog

def words : List String := ["בדאשרוש", "כ\"ע", "לא", "פליגי", "כי", "פליגי", "בדלא", "אשרוש"]

abbrev disputed3524 (rooted : Bool) : Bool := !rooted

theorem textualCase  :
    ((words.drop 0).take 4 = ["בדאשרוש", "כ\"ע", "לא", "פליגי"]) ∧
    (disputed3524 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["כי", "פליגי", "בדלא", "אשרוש"]) ∧
    (disputed3524 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RootedPotDispute
