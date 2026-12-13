import VerifiedTalmud.Catalog

namespace Talmud.LaterResidue
open Catalog

/- SOURCE: Niddah 67a:3.
MODELING: Giddel reports Rav’s concern that the intervening residue may have disappeared after immersion. Treat presence at immersion and subsequent loss as uncertain facts. Ignore later additions. -/

def absent (p : Person) (present : Prop) (lost : Prop) := p=«rav-giddel» ∧ (¬present ∨ lost)

theorem criterion (present : Prop) (lost : Prop) : absent «rav-giddel» present lost ∧ present ↔ present ∧ lost := by
  unfold absent at *
  grind

theorem consequence (present : Prop) (lost : Prop) (h : ¬lost) : absent «rav-giddel» present lost ↔ ¬present := by
  unfold absent at *
  grind

end Talmud.LaterResidue
