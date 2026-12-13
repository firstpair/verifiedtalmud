import VerifiedTalmud.Catalog

namespace Talmud.PriorWarning
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 11:2:7.
MODELING: Keep the proposed correspondence, the questioner’s alleged counterexample and Lakish’s prior-warning principle separate. The objection is not endorsed as fact. -/

def mapping (judicial : Prop) (warned : Prop) := judicial ↔ warned

def caseClaim (judicial : Prop) (warned : Prop) := judicial ∧ ¬warned

def prior (p : Person) (warned : Prop) (punished : Prop) := p=«rabbi-shimon-b-lakish» ∧ (punished → warned)

theorem independentRule (judicial : Prop) (warned : Prop) (punished : Prop) : caseClaim judicial warned → ¬mapping judicial warned ∧ (prior «rabbi-shimon-b-lakish» warned punished ↔ ¬punished) := by
  unfold mapping caseClaim prior at *
  grind

theorem limitedConverse (judicial : Prop) (warned : Prop) (punished : Prop) : warned → ¬judicial → prior «rabbi-shimon-b-lakish» warned punished ∧ ¬mapping judicial warned := by
  unfold mapping prior at *
  grind

end Talmud.PriorWarning
