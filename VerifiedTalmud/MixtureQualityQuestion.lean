import VerifiedTalmud.Catalog

namespace Talmud.MixtureQualityQuestion
open Catalog
set_option autoImplicit false

def cases (p : Person) (i f s : Prop) := p=«rabbi-yonah» ∧ ((f ↔ i) ∧ (s ↔ f))

theorem residual (i f s : Prop) (x : cases «rabbi-yonah» i f s) : (¬s ↔ ¬i) ∧ ¬(cases «rabbi-yonah» i (¬f) s) := by
  unfold cases at *
  grind

theorem separate (i f s r : Prop) (x : cases «rabbi-yonah» i f s) (y : cases «rabbi-yonah» (¬i) r s) : False := by
  unfold cases at *
  grind

end Talmud.MixtureQualityQuestion
