import VerifiedTalmud.Catalog

namespace Talmud.NezikinSequence
open Catalog

/- SOURCE: Bava Kamma 102a:14–15.
MODELING: For the present dispute followed by an anonymous ruling, test Huna's ordering concern against Yosef's treatment of Nezikin as one tractate. Canonical indicates relying on the transmitted sequence. -/

def huna (p : Person) (sameTractate : Prop) (canonical : Prop) (reversed : Prop) := p=«rav-huna» ∧ (sameTractate → canonical) ∧ (canonical → ¬reversed)

def yosef (p : Person) (sameTractate : Prop) := p=«rav-yosef-b-chiyya» ∧ sameTractate

theorem noReversalUnderUnity (sameTractate : Prop) (canonical : Prop) (reversed : Prop) : huna «rav-huna» sameTractate canonical reversed → yosef «rav-yosef-b-chiyya» sameTractate → canonical ∧ ¬reversed := by
  unfold huna yosef at *
  grind

theorem whatAReversalWouldImply (sameTractate : Prop) (canonical : Prop) (reversed : Prop) : huna «rav-huna» sameTractate canonical reversed → reversed → ¬canonical ∧ ¬yosef «rav-yosef-b-chiyya» sameTractate := by
  unfold huna yosef at *
  grind

end Talmud.NezikinSequence
