import VerifiedTalmud.Catalog

namespace Talmud.ReadingCustom
open Catalog
set_option autoImplicit false

def blessing (p : Person) (c b a : Prop) := p=«abaye» ∧ (b ∧ (c ↔ a))

theorem single (c b a : Prop) (h : blessing «abaye» c b a) : (b ∧ ¬a ↔ ¬c) ∧ (a → b) := by
  unfold blessing at *
  grind

theorem variation (c b a x y : Prop) (h : blessing «abaye» c b a) (k : blessing «abaye» (¬c) x y) : (b ↔ x) ∧ (a ↔ ¬y) := by
  unfold blessing at *
  grind

end Talmud.ReadingCustom
