import VerifiedTalmud.Catalog

namespace Talmud.NightAnalogy
open Catalog
set_option autoImplicit false

def night (p : Person) (d n m : Prop) := p=«rabbi-elazar-hakappar» ∧ (d ∧ ¬n ∧ m)

theorem asymmetry (d n m : Prop) (x : night «rabbi-elazar-hakappar» d n m) : ¬(m → n) ∧ (n → m) := by
  unfold night at *
  grind

theorem witness (d n m : Prop) (x : night «rabbi-elazar-hakappar» d n m) : (d ∧ m) ∧ ¬((d ↔ m) → (n ↔ m)) := by
  unfold night at *
  grind

end Talmud.NightAnalogy
