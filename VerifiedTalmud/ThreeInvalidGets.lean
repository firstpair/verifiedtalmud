import VerifiedTalmud.Catalog
/-! 86a:4. Three. Legitimate. -/
namespace Talmud.ThreeInvalidGets
open Catalog

def words : List String := ["מתני׳", "שלשה", "גיטין", "פסולין", "ואם", "נשאת", "הוולד", "כשר"]

abbrev legitimate5209 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 3 = ["שלשה", "גיטין", "פסולין"]) ∧
    (legitimate5209 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["ואם", "נשאת", "הוולד", "כשר"]) ∧
    (legitimate5209 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeInvalidGets
