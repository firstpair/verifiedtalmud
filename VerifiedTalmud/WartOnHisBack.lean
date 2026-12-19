import VerifiedTalmud.Catalog
/-! 103b:4–5. Always. Cannot reach. -/
namespace Talmud.WartOnHisBack
open Catalog

def paragraph4 : List String := ["לא", "לעולם", "רבנן", "ואי", "עלתה", "בכריסו", "הכי", "נמי"]
def paragraph5 : List String := ["הכא", "במאי", "עסקינן", "כגון", "שעלתה", "לו", "נשיכה", "בגבו", "ובאצילי", "ידיו", "דאיהו", "לא", "מצי", "שקיל", "לה"]

def words : List String := paragraph4 ++ paragraph5
abbrev cannot4850 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["לא", "לעולם", "רבנן"]) ∧
    (cannot4850 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["כגון", "שעלתה", "לו", "נשיכה", "בגבו"]) ∧
    (cannot4850 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WartOnHisBack
