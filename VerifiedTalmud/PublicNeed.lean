import VerifiedTalmud.Catalog

namespace Talmud.PublicNeed
open Catalog
set_option autoImplicit false

def summon (p : Person) (n r : Prop) := p=«rabbi-abahu» ∧ (n → r)

theorem challenge (n r : Prop) (h : summon «rabbi-abahu» n r) (k : ¬r) : ¬n ∧ ¬summon «rabbi-abahu» True r := by
  unfold summon at *
  grind

theorem scope (n : Prop) : (summon «rabbi-abahu» n True ∧ summon «rabbi-abahu» n False) ↔ ¬n := by
  unfold summon at *
  grind

end Talmud.PublicNeed
