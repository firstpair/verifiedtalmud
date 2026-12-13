import VerifiedTalmud.Catalog

namespace Talmud.SisterEvidence
open Catalog
set_option autoImplicit false

def clearance (p : Person) (ownChildren otherWitnesses priorUnion : Prop) :=
  ownChildren ∨ otherWitnesses ∨ p = «rabbi-elazar-b-shamua» ∧ priorUnion

theorem asymmetric (children witnesses : Prop) :
    clearance «rabbi-elazar-b-shamua» children False False ∧
    clearance «rabbi-elazar-b-shamua» False witnesses False ↔ children ∧ witnesses := by
  simp [clearance]

theorem pivotal (children witnesses prior : Prop) :
    clearance «rabbi-elazar-b-shamua» children witnesses prior ∧
    ¬(children ∨ witnesses) ↔ prior ∧ ¬children ∧ ¬witnesses := by
  unfold clearance
  grind

end Talmud.SisterEvidence
