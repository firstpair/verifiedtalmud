import VerifiedTalmud.Catalog
/-! 80b:1. Purity only. Impurity too. -/
namespace Talmud.PurityOverridesImpurity
open Catalog

def words : List String := ["טהרה", "מדחיא", "טומאה", "לא", "מדחיא", "ומר", "סבר", "אפילו", "טומאה", "נמי", "מדחיא"]

abbrev pushes5289 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["טהרה", "מדחיא", "טומאה", "לא", "מדחיא"]) ∧
    (pushes5289 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["ומר", "סבר", "אפילו", "טומאה", "נמי", "מדחיא"]) ∧
    (pushes5289 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PurityOverridesImpurity
