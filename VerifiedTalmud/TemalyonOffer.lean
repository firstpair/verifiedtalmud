import VerifiedTalmud.Catalog

namespace Talmud.TemalyonOffer
open Catalog
set_option autoImplicit false

def reward (p : Person) (c r t : Prop) := p=«ben-temalyon» ∧ ((c → r) ∧ (r → t))

theorem letter (c r t : Prop) (h : reward «ben-temalyon» c r t) (x : c) : r ∧ t := by
  unfold reward at *
  grind

theorem limit (c r t : Prop) (h : reward «ben-temalyon» c r t) (x : ¬t) : ¬c ∧ ¬r := by
  unfold reward at *
  grind

end Talmud.TemalyonOffer
