import VerifiedTalmud.Catalog

namespace Talmud.TitheAttribution
open Catalog

/- SOURCE: Bekhorot 61a:2–3.
MODELING: Test the suggested attribution to Yehuda against the implication drawn from Meir's reported objection. Use exchange for substitution status in the mistake case. -/

def proposal (p : Person) (exchange : Prop) (offered : Prop) := p=«rabbi-yehudah-b-ilai» ∧ exchange ∧ (exchange → ¬offered)

def inference (p : Person) (offered : Prop) := p=«rabbi-meir» ∧ offered

theorem tension (exchange : Prop) (offered : Prop) : inference «rabbi-meir» offered → exchange → ¬(exchange → ¬offered) := by
  unfold inference at *
  grind

theorem pointOfRepair (exchange : Prop) (offered : Prop) : inference «rabbi-meir» offered → ¬proposal «rabbi-yehudah-b-ilai» exchange offered ∧ ((exchange → ¬offered) ↔ ¬exchange) := by
  unfold proposal inference at *
  grind

end Talmud.TitheAttribution
