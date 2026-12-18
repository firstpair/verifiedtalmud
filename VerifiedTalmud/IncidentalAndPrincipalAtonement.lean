import VerifiedTalmud.Catalog
/-! 7b:1. For the positive commandment discussed at the page break, keep the two modes of atonement distinct. The question tests an inclusive notion of effect. Compare a test using only primary atonement with the inclusive one. No conclusion about validity of an offering follows from this test alone. -/
namespace Talmud.IncidentalAndPrincipalAtonement
open Catalog

def words : List String := ["מקיבעא", "לא", "מכפרא", "מקופיא", "מכפרא"]

abbrev effect1870 (primary incidental : Bool) := primary || incidental

theorem textualCase (p i : Bool) :
    ((words.drop 0).take 5 = ["מקיבעא", "לא", "מכפרא", "מקופיא", "מכפרא"]) ∧
    ((effect1870 p i = true ∧ p = false) ↔ p = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

theorem consequence (p i : Bool) :
    ((words.drop 0).take 3 = ["מקיבעא", "לא", "מכפרא"] ∧
     (words.drop 3).take 2 = ["מקופיא", "מכפרא"]) ∧
    (effect1870 p i ≠ effect1870 p false ↔ i = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> decide

end Talmud.IncidentalAndPrincipalAtonement
