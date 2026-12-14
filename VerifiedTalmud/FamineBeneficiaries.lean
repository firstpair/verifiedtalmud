import VerifiedTalmud.Catalog

namespace Talmud.FamineBeneficiaries
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:12:5.
MODELING: Model Tarfon’s stated aim for three hundred women, without deciding the disputed negative in the comparison. Assume eligibility and provision for each are separately necessary for universal coverage in an illustrative allocation. -/

def group (p : Person) (eligible : Nat) (ineligible : Nat) := p=«rabbi-tarfon» ∧ eligible+ineligible=300

def full (eligible : Nat) (capacity : Nat) := eligible=300 ∧ eligible≤capacity

theorem independentConstraints (eligible : Nat) (ineligible : Nat) (capacity : Nat) : group «rabbi-tarfon» eligible ineligible → 300≤capacity → (full eligible capacity ↔ ineligible=0) := by
  unfold group full at *
  grind

theorem shortfallBound (eligible : Nat) (ineligible : Nat) (capacity : Nat) : group «rabbi-tarfon» eligible ineligible → ∀ served : Nat, served≤eligible → served≤capacity → ineligible≤300-served ∧ 300-capacity≤300-served := by
  unfold group at *
  grind

end Talmud.FamineBeneficiaries
