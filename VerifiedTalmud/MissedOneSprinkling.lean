import VerifiedTalmud.Catalog
/-! 27b:1. One. Nothing. -/
namespace Talmud.MissedOneSprinkling
open Catalog

def words : List String := ["שאם", "חיסר", "אחת", "מן", "המתנות", "לא", "עשה", "כלום:"]

abbrev valid5619 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["שאם", "חיסר", "אחת", "מן", "המתנות"]) ∧
    (valid5619 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["לא", "עשה", "כלום:"]) ∧
    (valid5619 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MissedOneSprinkling
