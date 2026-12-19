import VerifiedTalmud.Catalog
/-! 51b:8. Asked. Made. -/
namespace Talmud.HowWithMaamar
open Catalog

def words : List String := ["כיצד", "עשה", "מאמר", "כו':"]

abbrev asked4976 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["כיצד"]) ∧
    (asked4976 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["עשה", "מאמר", "כו':"]) ∧
    (asked4976 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HowWithMaamar
