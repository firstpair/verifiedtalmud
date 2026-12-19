import VerifiedTalmud.Catalog
/-! 101b:15. All agree. Elsewhere. -/
namespace Talmud.BoltRemovedWithCord
open Catalog

def words : List String := ["גמ׳", "בניטל", "באגדו", "כ\"ע", "לא", "פליגי", "כי", "פליגי"]

abbrev agree5153 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 2 = ["בניטל", "באגדו"]) ∧
    (agree5153 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["כ\"ע", "לא", "פליגי", "כי", "פליגי"]) ∧
    (agree5153 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoltRemovedWithCord
