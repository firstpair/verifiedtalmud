import VerifiedTalmud.Catalog

namespace Talmud.StreetEnhancement
open Catalog
set_option autoImplicit false

def penalty (p : Person) (a b : Nat) := p=«rav-nahman-b-yitzhak» ∧ a<b

theorem threshold (a b k : Nat) (x : ¬penalty «rav-nahman-b-yitzhak» a b) : penalty «rav-nahman-b-yitzhak» a (b+k) ↔ k>a-b := by
  unfold penalty at *
  grind

theorem stable (a b k : Nat) : penalty «rav-nahman-b-yitzhak» (a+k) (b+k) ↔ penalty «rav-nahman-b-yitzhak» a b := by
  unfold penalty at *
  grind

end Talmud.StreetEnhancement
