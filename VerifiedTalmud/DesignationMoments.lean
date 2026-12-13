import VerifiedTalmud.Catalog

namespace Talmud.DesignationMoments
open Catalog
set_option autoImplicit false

def moment (p : Person) (b k t : Nat) := p=«rav-chisda» ∧ (t=b ∨ t=k)

theorem interior (b k t : Nat) (a : b<t) (h : t<k) : ¬moment «rav-chisda» b k t ∧ moment «rav-chisda» b k b ∧ moment «rav-chisda» b k k := by
  unfold moment at *
  grind

theorem unique (b k t u : Nat) (a : moment «rav-chisda» b k t) (h : moment «rav-chisda» b k u) (x : t<u) (d : b≤k) : t=b ∧ u=k := by
  unfold moment at *
  grind

end Talmud.DesignationMoments
