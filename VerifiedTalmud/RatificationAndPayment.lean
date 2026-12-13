import VerifiedTalmud.Catalog

namespace Talmud.RatificationAndPayment
open Catalog

/- SOURCE: Bava Metzia 16b:15–16.
MODELING: Distinguish the two reasons in Rabbi Yohanan's found-note rule. Grant ratification removes the concern about nonissuance for this analysis. Repaid denotes concern about prior payment. -/

def initial (ratified : Prop) (neverLoan : Prop) := ¬ratified ∧ neverLoan

def barred (p : Person) (ratified : Prop) (neverLoan : Prop) (repaid : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((¬ratified ∧ neverLoan) ∨ repaid)

theorem whatCertificationCannotDo (ratified : Prop) (neverLoan : Prop) (repaid : Prop) : ratified → ((barred «rabbi-yochanan-b-napacha» ratified neverLoan repaid ↔ repaid) ∧ ¬initial ratified neverLoan) := by
  unfold initial barred at *
  grind

theorem whenCertificationChangesOutcome (neverLoan : Prop) (repaid : Prop) : barred «rabbi-yochanan-b-napacha» False neverLoan repaid ∧ ¬barred «rabbi-yochanan-b-napacha» True neverLoan repaid ↔ neverLoan ∧ ¬repaid := by
  unfold barred at *
  grind

end Talmud.RatificationAndPayment
