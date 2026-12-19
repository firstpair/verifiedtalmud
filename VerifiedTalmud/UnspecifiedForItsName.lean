import VerifiedTalmud.Catalog
/-! 63a:4. Not for its name. Exempt. -/
namespace Talmud.UnspecifiedForItsName
open Catalog

def words : List String := ["טעמא", "דשלא", "לשמו", "הא", "סתמא", "לשמו", "הוא", "ופטור", "ואמאי", "לימא", "הואיל", "וראוי", "שלא", "לשמו", "בפנים"]

abbrev exempt4243 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["טעמא", "דשלא", "לשמו"]) ∧
    (exempt4243 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["הא", "סתמא", "לשמו", "הוא", "ופטור"]) ∧
    (exempt4243 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnspecifiedForItsName
