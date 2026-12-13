import VerifiedTalmud.Catalog

namespace Talmud.DocumentChain
open Catalog
set_option autoImplicit false

def chain (p : Person) (d c : Prop) := p=«rav» ∧ (c → d)

theorem compose (d c a : Prop) (x : chain «rav» d c) (a1 : a → c) : chain «rav» d a ∧ (¬d → ¬a) := by
  unfold chain at *
  grind

theorem insufficient (d c : Prop) : chain «rav» d c ∧ chain «rav» d (¬c) ↔ d := by
  unfold chain at *
  grind

end Talmud.DocumentChain
