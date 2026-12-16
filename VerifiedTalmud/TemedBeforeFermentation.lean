import VerifiedTalmud.Catalog
/-! 26a:10. The clause continues on 26b. For water that became impure later, contact with bath water works before fermentation. The continuation on 26b excludes water already impure at preparation even before fermentation. -/
namespace Talmud.TemedBeforeFermentation
open Catalog

def words : List String := ["ת\"ר", "התמד", "עד", "שלא", "החמיץ"]

abbrev effective572 (originallyPure fermented : Bool) := originallyPure && !fermented

theorem textualCase (f : Bool) :
    ((words.drop 1).take 4 = ["התמד", "עד", "שלא", "החמיץ"]) ∧
    (effective572 true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (p : Bool) :
    ((words.drop 2).take 3 = ["עד", "שלא", "החמיץ"]) ∧
    (effective572 p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TemedBeforeFermentation
