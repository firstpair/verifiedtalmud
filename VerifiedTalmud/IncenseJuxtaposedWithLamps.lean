import VerifiedTalmud.Catalog
/-! 59a:5. The flag says whether the rite is the incense. The lamps. -/
namespace Talmud.IncenseJuxtaposedWithLamps
open Catalog

def words : List String := ["ואיתקש", "קטרת", "לנרות"]

abbrev lastRite3106 (incense : Bool) : Bool := incense

theorem textualCase  :
    ((words.drop 0).take 2 = ["ואיתקש", "קטרת"]) ∧
    (lastRite3106 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["לנרות"]) ∧
    (lastRite3106 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncenseJuxtaposedWithLamps
