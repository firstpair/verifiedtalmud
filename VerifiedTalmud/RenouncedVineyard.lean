import VerifiedTalmud.Catalog
/-! 94a:19. Renounced, then harvested early. The poor’s gifts but not tithe. -/
namespace Talmud.RenouncedVineyard
open Catalog

def words : List String := ["מבעי", "ליה", "לכדתניא", "המפקיר", "כרמו", "והשכים", "לבקר", "ובצרו", "חייב", "בפרט", "ובעוללות", "ובשכחה", "ובפאה", "ופטור", "מן", "המעשר"]

abbrev obligated2725 (gift : String) : Bool := gift != "tithe"

theorem textualCase  :
    ((words.drop 3).take 5 = ["המפקיר", "כרמו", "והשכים", "לבקר", "ובצרו"]) ∧
    (obligated2725 "peah" = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 8 = ["חייב", "בפרט", "ובעוללות", "ובשכחה", "ובפאה", "ופטור", "מן", "המעשר"]) ∧
    (obligated2725 "tithe" = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RenouncedVineyard
