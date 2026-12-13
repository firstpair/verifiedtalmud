import VerifiedTalmud.Catalog

namespace Talmud.BostraMajority
open Catalog
set_option autoImplicit false

def dilution (p : Person) (a b : Nat) := 0<a ∧ (p=«rabbi-abahu» ∧ a<b ∨ p=«rav-zera» ∧ a≤b)

theorem tie (a b : Nat) : (dilution «rav-zera» a b ∧ ¬dilution «rabbi-abahu» a b) ↔ 0<a ∧ a=b := by
  have distinct : «rabbi-abahu» ≠ «rav-zera» := by decide
  unfold dilution at *
  grind

theorem extra (a b : Nat) (x : dilution «rav-zera» a b) : dilution «rabbi-abahu» a (b+1) ∧ (dilution «rabbi-abahu» a b ↔ a≠b) := by
  have distinct : «rabbi-abahu» ≠ «rav-zera» := by decide
  unfold dilution at *
  grind

end Talmud.BostraMajority
