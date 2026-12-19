import VerifiedTalmud.Catalog
/-! 19a:14. Yes. Asked. -/
namespace Talmud.MyStandingValue
open Catalog

def words : List String := ["איבעיא", "להו", "עומדי", "מהו"]

abbrev asked5331 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["איבעיא", "להו"]) ∧
    (asked5331 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["עומדי", "מהו"]) ∧
    (asked5331 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MyStandingValue
