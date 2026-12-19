import VerifiedTalmud.Catalog
/-! 33a:5. Not for display. Lends. -/
namespace Talmud.LendsNotForDisplay
open Catalog

def words : List String := ["לא", "לעולם", "שלא", "ליראות", "ואיידי", "דקתני", "רישא", "לא", "ישאילנו", "תנא", "סיפא", "משאילו"]

abbrev lends4953 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["לא", "לעולם", "שלא", "ליראות"]) ∧
    (lends4953 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["תנא", "סיפא", "משאילו"]) ∧
    (lends4953 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LendsNotForDisplay
