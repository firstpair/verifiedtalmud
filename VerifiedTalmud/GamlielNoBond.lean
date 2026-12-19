import VerifiedTalmud.Catalog
/-! 51a:13. Holds. None. -/
namespace Talmud.GamlielNoBond
open Catalog

def words : List String := ["ומדר\"ג", "סבר", "אין", "זיקה"]

abbrev bond4645 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 1 = ["ומדר\"ג"]) ∧
    (bond4645 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["סבר", "אין", "זיקה"]) ∧
    (bond4645 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GamlielNoBond
