import VerifiedTalmud.Catalog
/-! 59b:15. The small neck bib independently triggers the restriction on going out, regardless of the rings worn. In the absence of a bib this clause picks out nose rings alone. The model makes no ruling on earrings under other clauses. -/
namespace Talmud.TheBibAndTheNoseRing
open Catalog

def words : List String := ["ולא", "בקטלא:", "מאי", "קטלא", "מנקטא", "פארי:", "נזמים:", "נזמי", "האף:"]

abbrev listed847 (bib nose _ear : Bool) := bib || nose

theorem textualCase (nose ear : Bool) :
    ((words.drop 2).take 4 = ["מאי", "קטלא", "מנקטא", "פארי:"]) ∧
    (listed847 true nose ear = true) := by
  refine ⟨by decide, ?_⟩
  cases nose <;> cases ear <;> decide

theorem consequence (nose ear : Bool) :
    ((words.drop 6).take 3 = ["נזמים:", "נזמי", "האף:"]) ∧
    (listed847 false nose ear = true ↔ nose = true) := by
  refine ⟨by decide, ?_⟩
  cases nose <;> cases ear <;> decide

end Talmud.TheBibAndTheNoseRing
