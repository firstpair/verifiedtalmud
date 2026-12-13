import VerifiedTalmud.Catalog

namespace Talmud.LandSettlement
open Catalog
set_option autoImplicit false

def after (p : Person) (y : Nat) := p=«rabbi-elazar-b-shimon» ∧ (7+7≤y)

theorem second (y : Nat) : (after «rabbi-elazar-b-shimon» (7+y) ∧ ¬after «rabbi-elazar-b-shimon» y) ↔ 7≤y ∧ y<14 := by
  unfold after at *
  grind

theorem delay (y k : Nat) (x : ¬after «rabbi-elazar-b-shimon» y) : (after «rabbi-elazar-b-shimon» (y+k) ↔ 14-y≤k) ∧ ¬after «rabbi-elazar-b-shimon» (y+(13-y)) := by
  unfold after at *
  grind

end Talmud.LandSettlement
