import VerifiedTalmud.Catalog

namespace Talmud.CourtyardChain
open Catalog
set_option autoImplicit false

def links (p : Person) (c g r : Prop) := p=«rav-yosef-b-chiyya» ∧ (¬c → g) ∧ (c → r)

theorem infer (c g r : Prop) (h : links «rav-yosef-b-chiyya» c g r) (x : ¬g) : c ∧ r := by
  unfold links at *
  grind

theorem test (c g r : Prop) (h : links «rav-yosef-b-chiyya» c g r) (x : ¬r) : ¬c ∧ g := by
  unfold links at *
  grind

end Talmud.CourtyardChain
