import VerifiedTalmud.Catalog

namespace Talmud.ReverseCollection
open Catalog
set_option autoImplicit false

def transfer (p : Person) (c r : Prop) := p=«rav-safra» ∧ ((c → r) ∧ (¬c → ¬r))

theorem recover (c r : Prop) (x : transfer «rav-safra» c r) : (r → c) ∧ (¬r → ¬c) := by
  unfold transfer at *
  grind

theorem paired (a b c d : Prop) (x : transfer «rav-safra» a b) (y : transfer «rav-safra» c d) : (b ∧ ¬d ↔ a ∧ ¬c) := by
  unfold transfer at *
  grind

end Talmud.ReverseCollection
