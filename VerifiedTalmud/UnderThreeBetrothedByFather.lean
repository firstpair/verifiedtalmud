import VerifiedTalmud.Catalog
/-! 9a:3. Needed. Under three. -/
namespace Talmud.UnderThreeBetrothedByFather
open Catalog

def words : List String := ["לא", "צריכא", "באשת", "כהן", "ואיבעית", "אימא", "באשת", "ישראל", "וכגון", "דקביל", "בה", "אבוה", "קידושין", "פחותה", "מבת", "ג'", "שנים", "ויום", "אחד"]

abbrev needed5672 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["לא", "צריכא", "באשת", "כהן"]) ∧
    (needed5672 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["פחותה", "מבת", "ג'", "שנים", "ויום", "אחד"]) ∧
    (needed5672 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UnderThreeBetrothedByFather
