import VerifiedTalmud.Catalog

namespace Talmud.CaravanDelay
open Catalog
set_option autoImplicit false

def withhold (p : Person) (c n s : Prop) := p=«rav-zera» ∧ c ∧ (s ∨ n)

theorem variant (c n : Prop) : withhold «rav-zera» c n True ∧ ¬withhold «rav-zera» c n False ↔ c ∧ ¬n := by
  unfold withhold at *
  grind

theorem infer (c n s : Prop) (h : withhold «rav-zera» c n s) (a : ¬s ∨ ¬n) : c ∧ (s ↔ ¬n) := by
  unfold withhold at *
  grind

end Talmud.CaravanDelay
