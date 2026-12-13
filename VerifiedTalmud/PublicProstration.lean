import VerifiedTalmud.Catalog

namespace Talmud.PublicProstration
open Catalog

/- SOURCE: Taanit 14b:11.
MODELING: Elazar’s restriction on a prominent person. Answer denotes meeting Joshua’s benchmark, without imposing the English gloss about subjective certainty. -/

def rule (p : Person) (prominent : Prop) (answer : Prop) (may : Prop) := p=«rabbi-elazar-b-pedat» ∧ (prominent ∧ may → answer)

theorem contrapositive (prominent : Prop) (answer : Prop) (may : Prop) : prominent → ¬answer → (rule «rabbi-elazar-b-pedat» prominent answer may ↔ ¬may) := by
  unfold rule at *
  grind

theorem necessaryOnly (prominent : Prop) (answer : Prop) : answer → rule «rabbi-elazar-b-pedat» prominent answer True ∧ rule «rabbi-elazar-b-pedat» prominent answer False := by
  unfold rule at *
  grind

end Talmud.PublicProstration
