import VerifiedTalmud.Catalog

namespace Talmud.UnauthorizedUse
open Catalog
set_option autoImplicit false

def account (p : Person) (g i r : Prop) := p=«rava» ∧ g ∧ (r ↔ i)

theorem both (g : Prop) : account «rava» g True True ∧ account «rava» g False False ↔ g := by
  unfold account at *
  grind

theorem contrast (g i r : Prop) (x : account «rava» g i r) : account «rava» g (¬i) (¬r) ∧ ¬account «rava» g (¬i) r := by
  unfold account at *
  grind

end Talmud.UnauthorizedUse
