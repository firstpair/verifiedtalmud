import VerifiedTalmud.Catalog

namespace Talmud.OpeningDefinition
open Catalog

/- SOURCE: Shabbat 146a:11–12.
MODELING: Use Rabbah's necessary condition on openings at Torah level. Separate rabbinic restrictions from the definition. -/

def rule (p : Person) (ingress : Prop) (egress : Prop) (opening : Prop) := p=«rabbah-b-nachmani» ∧ (opening → ingress ∧ egress)

def barrel (ingress : Prop) (egress : Prop) := egress ∧ ¬ingress

theorem barrelException (ingress : Prop) (egress : Prop) (opening : Prop) : rule «rabbah-b-nachmani» ingress egress opening → barrel ingress egress → ¬opening := by
  unfold rule barrel at *
  grind

theorem analogyLimit (ingress : Prop) (egress : Prop) : egress → (rule «rabbah-b-nachmani» ingress egress True ↔ ingress) ∧ rule «rabbah-b-nachmani» ingress egress False := by
  unfold rule at *
  grind

end Talmud.OpeningDefinition
