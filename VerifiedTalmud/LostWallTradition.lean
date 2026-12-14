import VerifiedTalmud.Catalog

namespace Talmud.LostWallTradition
open Catalog
set_option autoImplicit false

def retained (p : Person) (t e r n : Prop) := p=«rabbi-elazar-b-yose» ∧ (((t ∨ e) → r) ∧ (r → n))

theorem unlisted (t e r n : Prop) (h : retained «rabbi-elazar-b-yose» t e r n) (k : t) (l : ¬e) : n ∧ ¬(n → e) := by
  unfold retained at *
  grind

theorem negative (t e r n : Prop) (h : retained «rabbi-elazar-b-yose» t e r n) (k : ¬n) : ¬t ∧ ¬e ∧ ¬r := by
  unfold retained at *
  grind

end Talmud.LostWallTradition
