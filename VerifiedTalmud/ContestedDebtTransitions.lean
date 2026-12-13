import VerifiedTalmud.Catalog

namespace Talmud.ContestedDebtTransitions
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 10:1:19.
MODELING: Compare the two opposite transitions between contested status and recognized loan. Only remission is settled here. Treat Jeremiah's question about civil recovery as distinct. -/

def change (priorLoan : Prop) (nowLoan : Prop) := ¬(priorLoan ↔ nowLoan)

def rule (priorLoan : Prop) (nowLoan : Prop) (remitted : Prop) := (priorLoan ∧ ¬nowLoan → ¬remitted) ∧ (¬priorLoan ∧ nowLoan → remitted)

theorem currentStatusControls (priorLoan : Prop) (nowLoan : Prop) (remitted : Prop) : change priorLoan nowLoan → (rule priorLoan nowLoan remitted ↔ (remitted ↔ nowLoan)) := by
  unfold change rule at *
  grind

theorem limitsOnExtrapolation (priorLoan : Prop) (nowLoan : Prop) : rule priorLoan nowLoan True ∧ rule priorLoan nowLoan False ↔ (priorLoan ↔ nowLoan) := by
  unfold rule at *
  grind

end Talmud.ContestedDebtTransitions
