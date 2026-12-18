import VerifiedTalmud.Catalog
/-! 35a:1. The flag says whether an olive-bulk is eaten in that time. Half a loaf’s eating. -/
namespace Talmud.NoOliveBulkInHalfALoaf
open Catalog

def words : List String := ["דליכא", "כזית", "בכדי", "אכילת", "פרס"]

abbrev teruma2745 (oliveInTime : Bool) : Bool := oliveInTime

theorem textualCase  :
    ((words.drop 0).take 2 = ["דליכא", "כזית"]) ∧
    (teruma2745 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["בכדי", "אכילת", "פרס"]) ∧
    (teruma2745 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoOliveBulkInHalfALoaf
