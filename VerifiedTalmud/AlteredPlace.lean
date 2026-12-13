import VerifiedTalmud.Catalog

namespace Talmud.AlteredPlace
open Catalog
set_option autoImplicit false

def disputed (p : Person) (n c : Prop) := p=«rav» ∧ ¬n ∧ ¬c

theorem mask (n c : Prop) : (disputed «rav» n c ↔ disputed «rav» (¬n) c) ↔ c := by
  unfold disputed at *
  grind

theorem infer (n c : Prop) (x : ¬disputed «rav» n c) : (¬c → n) ∧ (¬n → c) := by
  unfold disputed at *
  grind

end Talmud.AlteredPlace
