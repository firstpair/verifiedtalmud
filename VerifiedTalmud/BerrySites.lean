import VerifiedTalmud.Catalog

namespace Talmud.BerrySites
open Catalog
set_option autoImplicit false

def fit (p : Person) (b l s : Nat) := p=«rav-chisda» ∧ (1≤s ∧ s≤3 ∧ (b≤l ∨ 2≤s))

theorem concentration (b l s : Nat) (x : 1≤s) (y : s≤3) : (¬fit «rav-chisda» b l s ↔ l<b ∧ s=1) := by
  unfold fit at *
  grind

theorem redistribution (b l : Nat) : (¬fit «rav-chisda» b l 1 ∧ fit «rav-chisda» b l 2 ∧ fit «rav-chisda» b l 3) ↔ l<b := by
  unfold fit at *
  grind

end Talmud.BerrySites
