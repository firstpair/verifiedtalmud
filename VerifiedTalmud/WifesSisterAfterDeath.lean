import VerifiedTalmud.Catalog
/-! 49a:3. The flag says whether the wife lives. Same. -/
namespace Talmud.WifesSisterAfterDeath
open Catalog

def words : List String := ["אשתו", "שמתה", "מותר", "באחותה", "גרשה", "ומתה", "מותר", "באחותה", "נשאת", "לאחר", "ומתה", "מותר", "באחותה", "יבמתו", "שמתה", "מותר", "באחותה", "חלץ", "לה", "ומתה", "מותר", "באחותה", "נשאת", "לאחר", "ומתה", "מותר", "באחותה:"]

abbrev permitted3376 (wifeAlive : Bool) : Bool := !wifeAlive

theorem textualCase  :
    ((words.drop 0).take 4 = ["אשתו", "שמתה", "מותר", "באחותה"]) ∧
    (permitted3376 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["יבמתו", "שמתה", "מותר", "באחותה"]) ∧
    (permitted3376 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WifesSisterAfterDeath
