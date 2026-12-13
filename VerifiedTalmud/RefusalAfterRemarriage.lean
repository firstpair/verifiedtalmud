import VerifiedTalmud.Catalog

namespace Talmud.RefusalAfterRemarriage
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 13:1:4.
MODELING: Treat the two marriage stages in the example as separated by divorce. Test permanent loss of a right of refusal. -/

def caseRule (early : Nat) (divorce : Nat) (later : Nat) (barred : Prop) (eligible : Prop) (fatherChosen : Prop) (selfChosen : Prop) := early<divorce ∧ divorce<later ∧ barred ∧ eligible ∧ fatherChosen ∧ selfChosen

def permanent (early : Nat) (later : Nat) (barred : Prop) (eligible : Prop) := early<later ∧ barred → ¬eligible

theorem lossIsNotAbsorbing (early : Nat) (divorce : Nat) (later : Nat) (barred : Prop) (eligible : Prop) (fatherChosen : Prop) (selfChosen : Prop) : caseRule early divorce later barred eligible fatherChosen selfChosen → ¬permanent early later barred eligible := by
  unfold caseRule permanent at *
  grind

theorem aLocalRuleSurvives (early : Nat) (divorce : Nat) (later : Nat) (barred : Prop) (eligible : Prop) (fatherChosen : Prop) (selfChosen : Prop) : caseRule early divorce later barred eligible fatherChosen selfChosen → ∀ sameMarriage : Prop, ((sameMarriage ∧ barred → ¬eligible) ↔ ¬sameMarriage) := by
  unfold caseRule at *
  grind

end Talmud.RefusalAfterRemarriage
