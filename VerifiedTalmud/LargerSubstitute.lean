import VerifiedTalmud.Catalog

namespace Talmud.LargerSubstitute
open Catalog

/- SOURCE: Menachot 107b:6.
MODELING: Fix color and all unrelated qualifications. Compare the two size classes. -/

def strict (p : Person) (promisedLarge : Prop) (broughtLarge : Prop) := p=rabi ∧ (promisedLarge ↔ broughtLarge)

def first (promisedLarge : Prop) (broughtLarge : Prop) := promisedLarge → broughtLarge

theorem preciseDispute (promisedLarge : Prop) (broughtLarge : Prop) : ¬(strict rabi promisedLarge broughtLarge ↔ first promisedLarge broughtLarge) ↔ ¬promisedLarge ∧ broughtLarge := by
  unfold strict first at *
  grind

theorem jointFailure (promisedLarge : Prop) (broughtLarge : Prop) : ¬strict rabi promisedLarge broughtLarge ∧ ¬first promisedLarge broughtLarge ↔ promisedLarge ∧ ¬broughtLarge := by
  unfold strict first at *
  grind

end Talmud.LargerSubstitute
