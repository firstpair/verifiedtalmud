import VerifiedTalmud.Catalog

namespace Talmud.ProhibitionLevel
open Catalog
set_option autoImplicit false

def level (p : Person) (t b r : Prop) := p=«rabbi-yonah» ∧ ((b ↔ ¬t) ∧ (r ↔ t ∨ b))

theorem shared (t b r : Prop) (x : level «rabbi-yonah» t b r) : r ∧ (¬b ↔ t) := by
  unfold level at *
  grind

theorem underdetermined (r : Prop) : (level «rabbi-yonah» True False r ∧ level «rabbi-yonah» False True r ↔ r) ∧ ¬level «rabbi-yonah» True True r := by
  unfold level at *
  grind

end Talmud.ProhibitionLevel
