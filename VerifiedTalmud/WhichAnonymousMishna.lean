import VerifiedTalmud.Catalog
/-! 4a:3. Asked. Asked. -/
namespace Talmud.WhichAnonymousMishna
open Catalog

def words : List String := ["מכדי", "האי", "סתמא", "והאי", "סתמא", "מאי", "חזי", "דעביד", "כי", "האי", "סתמא", "לעביד", "כי", "האי", "סתמא"]

abbrev asked5437 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["מכדי", "האי", "סתמא", "והאי", "סתמא"]) ∧
    (asked5437 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["מאי", "חזי", "דעביד", "כי", "האי", "סתמא"]) ∧
    (asked5437 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichAnonymousMishna
