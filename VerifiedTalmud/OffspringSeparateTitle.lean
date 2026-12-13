import VerifiedTalmud.Catalog

namespace Talmud.OffspringSeparateTitle
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 3:1:6.
MODELING: Adopt the supplied negation in Hisda's offspring-only clause. Leave both the mixed purchase variant and existing pregnancy outside this two-case test. -/

def cases (p : Person) (animal : Prop) (future : Prop) (takes : Prop) := p=«rav-chisda» ∧ (animal ↔ ¬future) ∧ (animal → takes) ∧ (future → ¬takes)

theorem recoveringTheObject (animal : Prop) (future : Prop) (takes : Prop) : cases «rav-chisda» animal future takes → (takes ↔ animal) := by
  unfold cases at *
  grind

theorem changingObjects (animal : Prop) (future : Prop) (takes : Prop) : cases «rav-chisda» animal future takes → ∀ f t : Prop, cases «rav-chisda» (¬animal) f t → ¬(future ↔ f) ∧ ¬(takes ↔ t) := by
  unfold cases at *
  grind

end Talmud.OffspringSeparateTitle
