import VerifiedTalmud.Catalog

namespace Talmud.PainOffers
open Catalog
set_option autoImplicit false

def award (p : Person) (a b c : Nat) := p=«rav-zera» ∧ c=a ∨ p=«mar-ukva» ∧ c=b

theorem same (a b c : Nat) : (award «rav-zera» a b c ∧ award «mar-ukva» a b c) ↔ a=b ∧ c=b := by
  have distinct : «rav-zera» ≠ «mar-ukva» := by decide
  unfold award at *
  grind

theorem difference (a b c d : Nat) (x : award «rav-zera» a b c) (y : award «mar-ukva» a b d) : (c<d ↔ a<b) ∧ (d<c ↔ b<a) := by
  have distinct : «rav-zera» ≠ «mar-ukva» := by decide
  unfold award at *
  grind

end Talmud.PainOffers
