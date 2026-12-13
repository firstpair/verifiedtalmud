import VerifiedTalmud.Catalog

namespace Talmud.PaschalBaseInference
open Catalog

/- SOURCE: Pesachim 64b:17–19.
MODELING: Separate Rabbi Yose HaGelili's plural reading from Rabbi Elazar's additional analogy about the side of the altar in the Passover case. Test only these implications. -/

def plural (p : Person) (firstborn : Prop) (tithe : Prop) (paschal : Prop) (application : Prop) (parts : Prop) := p=«rabbi-yose-hagelili» ∧ (firstborn ∨ tithe ∨ paschal → application ∧ parts)

def analogy (p : Person) (paschal : Prop) (application : Prop) (baseSide : Prop) := p=«rabbi-elazar-b-pedat» ∧ (paschal ∧ application → baseSide)

theorem compositeRequirement (firstborn : Prop) (tithe : Prop) (paschal : Prop) (application : Prop) (parts : Prop) (baseSide : Prop) : plural «rabbi-yose-hagelili» firstborn tithe paschal application parts → analogy «rabbi-elazar-b-pedat» paschal application baseSide → ¬(parts ∧ application ∧ baseSide) → ¬paschal := by
  unfold plural analogy at *
  grind

theorem independentContribution (firstborn : Prop) (tithe : Prop) (paschal : Prop) (application : Prop) (parts : Prop) (baseSide : Prop) : plural «rabbi-yose-hagelili» firstborn tithe paschal application parts → (¬analogy «rabbi-elazar-b-pedat» paschal application baseSide ↔ paschal ∧ ¬baseSide) := by
  unfold plural analogy at *
  grind

end Talmud.PaschalBaseInference
