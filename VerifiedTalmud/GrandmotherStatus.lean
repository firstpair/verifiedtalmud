import VerifiedTalmud.Catalog

namespace Talmud.GrandmotherStatus
open Catalog
set_option autoImplicit false

def tension (p : Person) (g v a : Prop) := p=«rav» ∧ ((g → v) ∧ (a → ¬v))

theorem scope (g v a : Prop) (x : tension «rav» g v a) : ¬(g ∧ a) := by
  unfold tension at *
  grind

theorem resolve (g : Prop) (x : tension «rav» g False True) : ¬g ∧ tension «rav» True True False := by
  unfold tension at *
  grind

end Talmud.GrandmotherStatus
