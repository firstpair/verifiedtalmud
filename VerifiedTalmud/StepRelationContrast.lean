import VerifiedTalmud.Catalog

namespace Talmud.StepRelationContrast
open Catalog

/- SOURCE: Yevamot 21a:14–17.
MODELING: Focus on the suggested analogous statement by the father-in-law's wife, with daughterBar here referring only to the sister-of-wife ground. Lifetime denotes the duration of that ground. -/

def analogy (wifeAllowed : Prop) (daughterBar : Prop) := wifeAllowed ∧ daughterBar

def temporary (daughterBar : Prop) (lifetime : Prop) := daughterBar ↔ lifetime

theorem durationMatters (wifeAllowed : Prop) (daughterBar : Prop) (lifetime : Prop) : temporary daughterBar lifetime → wifeAllowed → (analogy wifeAllowed daughterBar ↔ lifetime) := by
  unfold analogy temporary at *
  grind

theorem whyNoUnconditionalParallel (wifeAllowed : Prop) : ¬∀ t : Prop, ∀ b : Prop, temporary b t → analogy wifeAllowed b := by
  unfold temporary analogy
  intro h; have q := h False False (by grind); grind

end Talmud.StepRelationContrast
