import VerifiedTalmud.Catalog

namespace Talmud.LeviteAccess
open Catalog
set_option autoImplicit false

def basis (p : Person) (owner levite : Prop) := p = «rabbi-yannai» ∧ owner ∧ ¬levite

theorem symmetric (a b : Prop) : (¬basis «rabbi-yannai» a b ∧ ¬basis «rabbi-yannai» b a) ↔ (a ↔ b) := by
  unfold basis at *
  grind

theorem pool (a b c d : Prop) (x : basis «rabbi-yannai» a b) :
    (¬basis «rabbi-yannai» (a ∨ c) (b ∨ d)) ↔ d := by
  unfold basis at *
  grind

end Talmud.LeviteAccess
