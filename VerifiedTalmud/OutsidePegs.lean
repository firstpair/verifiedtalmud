import VerifiedTalmud.Catalog

namespace Talmud.OutsidePegs
open Catalog

/- SOURCE: Eruvin 8b:16–18.
MODELING: Hisda's reversal concerns a beam supported outside. Rava denies permission there even on the restrictive view of the space underneath. Represent his overhead requirement only as necessary. -/

def hisda (p : Person) (underneath : Prop) := p=«rav-chisda» ∧ ¬underneath

def gate (p : Person) (overWall : Prop) := p=rava ∧ overWall

theorem disagreementAtThePegs (underneath : Prop) (overWall : Prop) : ¬overWall → (hisda «rav-chisda» underneath ∧ ¬gate rava overWall ↔ ¬underneath) := by
  unfold hisda gate at *
  grind

theorem whatAPermissiveAnswerImplies (underneath : Prop) (overWall : Prop) : underneath → (hisda «rav-chisda» underneath ∨ gate rava overWall) → overWall := by
  unfold hisda gate at *
  grind

end Talmud.OutsidePegs
