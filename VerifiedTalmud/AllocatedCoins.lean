import VerifiedTalmud.Catalog

namespace Talmud.AllocatedCoins
open Catalog
set_option autoImplicit false

def specified (p : Person) (i n b : Prop) := p=«rav-ashi» ∧ i ∨ n ∨ b

theorem variant (i n : Prop) : specified «rav-ashi» i n True ∧ ¬specified «rav-ashi» i n False ↔ ¬i ∧ ¬n := by
  unfold specified at *
  grind

theorem minimal (i n b : Prop) (x : specified «rav-ashi» i n b) (a : ¬i) : (¬b → n) ∧ (¬n → b) := by
  unfold specified at *
  grind

end Talmud.AllocatedCoins
