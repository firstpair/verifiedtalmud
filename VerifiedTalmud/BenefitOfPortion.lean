import VerifiedTalmud.Catalog

namespace Talmud.BenefitOfPortion
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 2:7:6.
MODELING: Formalize the suggested reconciliation that physical transfer matters only through the benefit represented. Restrict to a qualifying transaction apart from the disputed element. -/

def body (p : Person) (delivered : Prop) (value : Prop) (effective : Prop) := p=«rabbi-elazar-b-pedat» ∧ (effective ↔ delivered ∧ value)

def benefit (p : Person) (value : Prop) (effective : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (effective ↔ value)

theorem unrepresentedBenefit (delivered : Prop) (value : Prop) (effective : Prop) : body «rabbi-elazar-b-pedat» delivered value effective → (¬benefit «rabbi-yochanan-b-napacha» value effective ↔ value ∧ ¬delivered) := by
  unfold body benefit at *
  grind

theorem commonNegative (delivered : Prop) (value : Prop) (effective : Prop) : delivered → ¬value → body «rabbi-elazar-b-pedat» delivered value effective ∨ benefit «rabbi-yochanan-b-napacha» value effective → ¬effective ∧ body «rabbi-elazar-b-pedat» delivered value effective ∧ benefit «rabbi-yochanan-b-napacha» value effective := by
  unfold body benefit at *
  grind

end Talmud.BenefitOfPortion
