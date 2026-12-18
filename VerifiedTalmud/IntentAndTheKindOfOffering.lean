import VerifiedTalmud.Catalog
/-! 11a:1. Follow the aligned continuation. True inside some denotes a guilt offering for the espoused maidservant case and false a sin offering in the comparison cases. Ignore other consequences. Hold all independent conditions fixed. The comparison concerns only the two offerings in this discussion. -/
namespace Talmud.IntentAndTheKindOfOffering
open Catalog

def words : List String := ["שעשה", "בה", "את", "המזיד", "כשוגג"]

abbrev offering1520 (espoused intentional : Bool) : Option Bool := if espoused then some true else if intentional then none else some false

theorem textualCase (e : Bool) :
    ((words.drop 0).take 5 = ["שעשה", "בה", "את", "המזיד", "כשוגג"]) ∧
    (offering1520 e true = offering1520 e false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e i : Bool) :
    ((words.drop 0).take 5 = ["שעשה", "בה", "את", "המזיד", "כשוגג"]) ∧
    (offering1520 e i = none ↔ e = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases i <;> decide

end Talmud.IntentAndTheKindOfOffering
