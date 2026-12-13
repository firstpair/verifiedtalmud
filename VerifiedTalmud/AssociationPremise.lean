import VerifiedTalmud.Catalog
/-! 20a:5. Abaye gives a conditional argument about liability through association rather than deciding the premise. -/
namespace Talmud.AssociationPremise
open Catalog

inductive Formula where | utterance | association deriving DecidableEq
def binds (p : Person) (equivalent : Bool) (f : Formula) :=
  p = «abaye» ∧ (f = .utterance ∨ equivalent = true)
theorem test (b : Bool) : (binds «abaye» b .utterance ↔ binds «abaye» b .association) ↔ b = true := by
  cases b <;> simp [binds]
theorem underdetermined : ∃ a b, binds «abaye» a .utterance ∧ binds «abaye» b .utterance ∧
    binds «abaye» a .association ∧ ¬ binds «abaye» b .association := by exact ⟨true,false,by simp [binds]⟩

end Talmud.AssociationPremise
