import VerifiedTalmud.Catalog
/-! 36a:1. The objection turns on a consumer outside the group observing ritual purity for food. Track the prohibition conveyed by residue separately from ritual impurity. Compare only these two grounds. -/
namespace Talmud.ImpureVesselsAndProhibitedResidue
open Catalog

def words : List String := ["זליפתן", "של", "כלים", "טמאים", "אוסרתן", "אטו", "כולי", "עלמא", "אוכלי", "טהרות", "נינהו", "אלא", "זליפתן", "של", "כלים", "אסורין", "אוסרתן"]

abbrev initial72 (impure observes : Bool) := impure && observes
abbrev revised72 (forbidden : Bool) := forbidden

theorem textualCase (i : Bool) :
    ((words.drop 0).take 5 = ["זליפתן", "של", "כלים", "טמאים", "אוסרתן"] ∧
     (words.drop 5).take 6 = ["אטו", "כולי", "עלמא", "אוכלי", "טהרות", "נינהו"]) ∧
    (initial72 i false = false ∧ initial72 i true = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (f i : Bool) :
    ((words.drop 11).take 6 = ["אלא", "זליפתן", "של", "כלים", "אסורין", "אוסרתן"]) ∧
    ((revised72 f ≠ initial72 i false) ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases i <;> decide

end Talmud.ImpureVesselsAndProhibitedResidue
