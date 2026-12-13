import VerifiedTalmud.Catalog

namespace Talmud.BurialOrPayment
open Catalog

/- SOURCE: Ketubot 81a:2.
MODELING: Abaye answers Rava with two claims against the heir. Test their joint force without deciding whether paying and burial can coincide. -/

def burialOrPayment (p : Person) (inherits : Prop) (buries : Prop) (pays : Prop) := p=abaye ∧ ((inherits → buries) ∧ (¬buries → pays))

theorem criterion (inherits : Prop) (buries : Prop) (pays : Prop) (h : burialOrPayment abaye inherits buries pays) : buries ∨ pays := by
  unfold burialOrPayment at *
  grind

theorem consequence (inherits : Prop) (pays : Prop) : burialOrPayment abaye inherits False pays ↔ ¬inherits ∧ pays := by
  unfold burialOrPayment at *
  grind

end Talmud.BurialOrPayment
