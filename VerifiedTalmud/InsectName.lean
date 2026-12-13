import VerifiedTalmud.Catalog

namespace Talmud.InsectName
open Catalog
set_option autoImplicit false

def locust (p : Person) (n c : Prop) (w t : Nat) := p=«rav-achai» ∧ (n ∧ c ∧ w≤t ∧ t<w+w)

theorem name (c : Prop) (w t : Nat) (x : locust «rav-achai» True c w t) : ¬locust «rav-achai» False c w t ∧ 0<w := by
  unfold locust at *
  grind

theorem coverage (w t : Nat) (h : w+w=t) (x : 0<w) : ¬locust «rav-achai» True True w t ∧ locust «rav-achai» True True (w+1) t := by
  unfold locust at *
  grind

end Talmud.InsectName
