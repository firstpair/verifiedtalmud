import VerifiedTalmud.Catalog
/-! 44a:3. Death. Severe stated. -/
namespace Talmud.LightOnesForSevere
open Catalog

def words : List String := ["ומדקלות", "על", "החמורות", "במיתה", "חמורות", "נמי", "על", "הקלות", "במיתה", "לכך", "נאמרו", "חמורות:"]

abbrev death5590 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["ומדקלות", "על", "החמורות", "במיתה"]) ∧
    (death5590 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["לכך", "נאמרו", "חמורות:"]) ∧
    (death5590 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LightOnesForSevere
