import VerifiedTalmud.Catalog
/-! 23b:18. Asked. If. -/
namespace Talmud.MenachotWhoIfRabbis
open Catalog

def words : List String := ["מני", "אי", "רבנן", "וכו'"]

abbrev asked5618 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["מני"]) ∧
    (asked5618 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["אי", "רבנן", "וכו'"]) ∧
    (asked5618 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MenachotWhoIfRabbis
