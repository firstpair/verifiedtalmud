import VerifiedTalmud.Catalog

namespace Talmud.PileStones
open Catalog
set_option autoImplicit false

def account (p : Person) (t s b : Prop) := p=«rav-nachman-b-yaakov» ∧ ((t ∧ s) ∨ b)

theorem pile (t s b : Prop) (h : account «rav-nachman-b-yaakov» t s b) (x : ¬s) : b ∧ ¬account «rav-nachman-b-yaakov» t s False ∧ account «rav-nachman-b-yaakov» False s b := by
  unfold account at *
  grind

theorem pair (t s u v : Prop) (x : account «rav-nachman-b-yaakov» t s False) (y : ¬account «rav-nachman-b-yaakov» u v False) (h : t ↔ u) : t ∧ u ∧ s ∧ ¬v := by
  unfold account at *
  grind

end Talmud.PileStones
