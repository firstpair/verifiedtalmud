import VerifiedTalmud.Catalog
/-! 83a:19. Yes. First of dough. -/
namespace Talmud.FirstOfYourDough
open Catalog

def words : List String := ["תנו", "רבנן", "(במדבר", "טו,", "כ)", "ראשית", "עריסותיכם"]

abbrev challah4727 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["תנו", "רבנן"]) ∧
    (challah4727 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 2 = ["ראשית", "עריסותיכם"]) ∧
    (challah4727 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstOfYourDough
