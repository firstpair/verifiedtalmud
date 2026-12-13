import VerifiedTalmud.Catalog

namespace Talmud.SpeechAndReception
open Catalog

/- SOURCE: Makkot 23a:5.
MODELING: Compare Elazar ben Azarya's three speech categories with the reading limited to reception and false testimony. Model the scope of criticism only. -/

def surface (accepts : Prop) (falseWitness : Prop) := accepts ∨ falseWitness

def expanded (p : Person) (relates : Prop) (accepts : Prop) (falseWitness : Prop) := p=«rabbi-elazar-b-azaryah» ∧ (relates ∨ accepts ∨ falseWitness)

theorem additionalCase (relates : Prop) (accepts : Prop) (falseWitness : Prop) : expanded «rabbi-elazar-b-azaryah» relates accepts falseWitness ∧ ¬surface accepts falseWitness ↔ relates ∧ ¬accepts ∧ ¬falseWitness := by
  unfold surface expanded at *
  grind

theorem independentGround (relates : Prop) (accepts : Prop) (falseWitness : Prop) : ¬falseWitness → (expanded «rabbi-elazar-b-azaryah» relates accepts falseWitness ↔ expanded «rabbi-elazar-b-azaryah» accepts relates False) := by
  unfold expanded at *
  grind

end Talmud.SpeechAndReception
