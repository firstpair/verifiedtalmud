import VerifiedTalmud.Catalog
/-! 10b:7. Represent unresolved evidence by none. The question asks for the source of this principle and supplies no derivation here. For comparison assume decisive new evidence fixes the status regardless of its prior value. -/
namespace Talmud.PresumptionAndLaterEvidence
open Catalog

def words : List String := ["מנא", "הא", "מלתא", "דאמור", "רבנן", "אוקי", "מילתא", "אחזקיה"]

abbrev resolveStatus (prior : Bool) (evidence : Option Bool) := evidence.getD prior

theorem textualCase (p : Bool) :
    ((words.drop 5).take 3 = ["אוקי", "מילתא", "אחזקיה"]) ∧
    (resolveStatus p none = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e : Option Bool) :
    ((words.drop 0).take 5 = ["מנא", "הא", "מלתא", "דאמור", "רבנן"] ∧
     (words.drop 5).take 3 = ["אוקי", "מילתא", "אחזקיה"]) ∧
    (resolveStatus true e ≠ resolveStatus false e ↔ e = none) := by
  refine ⟨by decide, ?_⟩
  cases e with | none => decide | some b => cases b <;> decide

end Talmud.PresumptionAndLaterEvidence
