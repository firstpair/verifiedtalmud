import VerifiedTalmud.Catalog

namespace Talmud.WheatDeliveryGrounds
open Catalog
set_option autoImplicit false

def account (p : Person) (m a d : Prop) := p=«rav-nachman-b-yaakov» ∧ (d ∧ (m → a) ∧ (a → d))

theorem paired (m a d : Prop) (x : account «rav-nachman-b-yaakov» m a d) (k : m) : a ∧ d := by
  unfold account at *
  grind

theorem limit : account «rav-nachman-b-yaakov» False False True ∧ account «rav-nachman-b-yaakov» False True True := by
  unfold account at *
  grind

end Talmud.WheatDeliveryGrounds
