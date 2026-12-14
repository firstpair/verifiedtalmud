import VerifiedTalmud.Catalog

namespace Talmud.SeparateCourtyards
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 6:9:1.
MODELING: Fix passage through the outer courtyard. Use the opening mixed cases and contrast Akiva’s exception with the permissive reading when both courtyards arranged separate eruvin. Require at least one arrangement. -/

def opening (innerReady : Prop) (outerReady : Prop) (allowed : Prop) := (innerReady ∧ ¬outerReady → ¬allowed) ∧ (outerReady ∧ ¬innerReady → ¬allowed)

def akiva (p : Person) (innerReady : Prop) (outerReady : Prop) (allowed : Prop) := p=Person.akiva ∧ (innerReady ∧ outerReady → ¬allowed)

def permissive (innerReady : Prop) (outerReady : Prop) (allowed : Prop) := innerReady ∧ outerReady → allowed

theorem noSurvivingOuterPermission (innerReady : Prop) (outerReady : Prop) (allowed : Prop) : innerReady ∨ outerReady → opening innerReady outerReady allowed → akiva Person.akiva innerReady outerReady allowed → ¬allowed := by
  unfold opening akiva at *
  grind

theorem alternativeClassification (innerReady : Prop) (outerReady : Prop) (allowed : Prop) : innerReady ∨ outerReady → opening innerReady outerReady allowed → permissive innerReady outerReady allowed → (allowed ↔ innerReady ∧ outerReady) := by
  unfold opening permissive at *
  grind

end Talmud.SeparateCourtyards
