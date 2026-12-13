import VerifiedTalmud.Catalog

namespace Talmud.PriorHallel
open Catalog
set_option autoImplicit false

def bless (p : Person) (c b a : Prop) := p=«abaye» ∧ (b ∧ (a ↔ c))

theorem invariant (c b a : Prop) (x : bless «abaye» c b a) : b ∧ bless «abaye» (¬c) b (¬a) := by
  unfold bless at *
  grind

theorem omission (c b : Prop) (x : bless «abaye» c b False) : ¬c ∧ b ∧ ¬ bless «abaye» True b False := by
  unfold bless at *
  grind

end Talmud.PriorHallel
