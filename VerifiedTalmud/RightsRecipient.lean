import VerifiedTalmud.Catalog

namespace Talmud.RightsRecipient
open Catalog
set_option autoImplicit false

def transfer (p : Person) (n r : Nat) := p=«abaye» ∧ n=2 ∧ r=1 ∨ p=«rabbah-b-nachmani» ∧ n=1 ∧ r=1

theorem remaining (n r : Nat) (x : transfer «abaye» n r ∨ transfer «rabbah-b-nachmani» n r) : (n-r=1 ↔ transfer «abaye» n r) ∧ r≤n := by
  have distinct : «abaye» ≠ «rabbah-b-nachmani» := by decide
  unfold transfer at *
  grind

theorem observation (r : Nat) : (transfer «abaye» 2 r ∧ transfer «rabbah-b-nachmani» 1 r) ↔ r=1 := by
  have distinct : «abaye» ≠ «rabbah-b-nachmani» := by decide
  unfold transfer at *
  grind

end Talmud.RightsRecipient
