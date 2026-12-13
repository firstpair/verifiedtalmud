import VerifiedTalmud.Catalog

namespace Talmud.WeighingSafeguard
open Catalog

/- SOURCE: Shabbat 22b:1.
MODELING: Compare blanket disqualification of an intermediate use with Rabba's risk of a failed match of weights. Assume the stated sacred purpose and distinguish uncertainty of eventual use. -/

def blanket (sacred : Prop) (intermediate : Prop) := sacred ∧ ¬intermediate

def risk (p : Person) (sacred : Prop) (uncertain : Prop) := p=«rabbah-b-nachmani» ∧ sacred ∧ ¬uncertain

theorem permissiveIntermediateUse (sacred : Prop) (uncertain : Prop) (intermediate : Prop) : risk «rabbah-b-nachmani» sacred uncertain ∧ ¬blanket sacred intermediate ↔ sacred ∧ intermediate ∧ ¬uncertain := by
  unfold blanket risk at *
  grind

theorem limitOfAnalogy  : ¬blanket True True ∧ risk «rabbah-b-nachmani» True False ∧ ¬risk «rabbah-b-nachmani» True True := by
  unfold blanket risk at *
  grind

end Talmud.WeighingSafeguard
