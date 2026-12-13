import VerifiedTalmud.Catalog

namespace Talmud.DistantProphecy
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 9:2:3.
MODELING: Compare Zeira’s appeal to prior knowledge and Ila’s possible expectation of remoteness as rival sufficient arguments. -/

def zeira (p : Person) (known : Prop) (newFact : Prop) := p=«rav-zera» ∧ (known → ¬newFact)

def ila (p : Person) (known : Prop) (remote : Prop) (newFact : Prop) := p=«rabbi-ila-jerusalem» ∧ (known ∧ remote → newFact)

theorem directClash (known : Prop) (remote : Prop) (newFact : Prop) : zeira «rav-zera» known newFact → ila «rabbi-ila-jerusalem» known remote newFact → ¬(known ∧ remote) := by
  unfold zeira ila at *
  grind

theorem roomForAgreement (known : Prop) (remote : Prop) (newFact : Prop) : known → (zeira «rav-zera» known newFact ∧ ila «rabbi-ila-jerusalem» known remote newFact ↔ ¬remote ∧ ¬newFact) := by
  unfold zeira ila at *
  grind

end Talmud.DistantProphecy
