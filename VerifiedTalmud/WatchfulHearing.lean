import VerifiedTalmud.Catalog
import VerifiedTalmud.GedaliahWarning
/-! Niddah 61a:15–16. SOURCE: Rava separates taking a report as true
from taking it into account. MODEL: two independent Boolean decisions.
The preceding episode illustrates only the failure to take care. -/
namespace Talmud.WatchfulHearing
open Catalog

def response (p : Person) (accept heed : Bool) :=
  p = «rava» ∧ accept = false ∧ heed = true

theorem precaution (accept heed : Bool) :
    response «rava» accept heed ↔ accept = false ∧ heed = true := by simp [response]

theorem independence : ∃ a h, response «rava» a h ∧ a ≠ h :=
  ⟨false,true,⟨rfl,rfl,rfl⟩,by decide⟩

theorem conflation (x : Bool) : ¬response «rava» x x := by
  cases x <;> simp [response]

theorem neglect (a b : Bool) (h : GedaliahWarning.imputed «gedaliah» «johanan-b-the-bald» b) :
    ¬response «rava» a b := by
  intro r
  exact Bool.false_ne_true (h.2.2.symm.trans r.2.2)

end Talmud.WatchfulHearing
