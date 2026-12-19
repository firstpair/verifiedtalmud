import VerifiedTalmud.Catalog
/-! 15b:1. The flag says whether Hillel’s view. Permit; may slaughter. -/
namespace Talmud.PlowingCowInSabbatical
open Catalog

def words : List String := ["ומנא", "תימרא", "דאמרינן", "כי", "האי", "גוונא", "דתנן", "בש\"א", "לא", "ימכור", "אדם", "פרה", "החורשת", "בשביעית", "וב\"ה", "מתירין", "מפני", "שיכול", "לשוחטה"]

abbrev sell3981 (hillel : Bool) : Bool := hillel

theorem textualCase  :
    ((words.drop 8).take 6 = ["לא", "ימכור", "אדם", "פרה", "החורשת", "בשביעית"]) ∧
    (sell3981 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["וב\"ה", "מתירין", "מפני", "שיכול", "לשוחטה"]) ∧
    (sell3981 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlowingCowInSabbatical
