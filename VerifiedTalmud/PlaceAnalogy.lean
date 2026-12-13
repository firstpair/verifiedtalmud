import VerifiedTalmud.Catalog

namespace Talmud.PlaceAnalogy
open Catalog
set_option autoImplicit false

def majority (p : Person) (a b c : Nat) := p=«rav-chisda» ∧ (a≤c ∧ c<a+b)

theorem threshold (a b c : Nat) (x : majority «rav-chisda» a b c) : (c-a<b) ∧ (b≤c → 0<a) := by
  unfold majority at *
  grind

theorem location (a b c : Nat) (x : majority «rav-chisda» a b c) : (¬ majority «rav-chisda» 0 b c ↔ b≤c) ∧ (¬ majority «rav-chisda» 0 b c → c-b<a) := by
  unfold majority at *
  grind

end Talmud.PlaceAnalogy
