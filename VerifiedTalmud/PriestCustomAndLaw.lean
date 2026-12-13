import VerifiedTalmud.Catalog

namespace Talmud.PriestCustomAndLaw
open Catalog

/- SOURCE: Kiddushin 78b:5.
MODELING: Compare Ulla's legal conclusion following Yose with the later priestly restraint, treating the same match as avoided by custom. -/

def law (p : Person) (eligible : Prop) := p=«ulla» ∧ eligible

def customary (chosen : Prop) := ¬chosen

theorem notAConverse (eligible : Prop) (chosen : Prop) : law «ulla» eligible → customary chosen → (chosen → eligible) ∧ ¬(eligible → chosen) := by
  unfold law customary at *
  grind

theorem modelingRestraint (eligible : Prop) (chosen : Prop) : law «ulla» eligible → customary chosen → ∀ f : Prop, ((chosen ↔ eligible ∧ f) ↔ ¬f) := by
  unfold law customary at *
  grind

end Talmud.PriestCustomAndLaw
