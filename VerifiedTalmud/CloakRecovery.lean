import VerifiedTalmud.Catalog

namespace Talmud.CloakRecovery
open Catalog
set_option autoImplicit false

def recovery (p : Person) (i v n : Nat) := i≤v ∧ (p=«abaye» ∧ n=i ∨ p=«rava» ∧ n=v)

theorem balance (i v a b : Nat) (x : recovery «abaye» i v a) (y : recovery «rava» i v b) : b-a=v-i ∧ (a=b ↔ i=v) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold recovery at *
  grind

theorem actual (a b : Nat) (x : recovery «abaye» 4 5 a) (y : recovery «rava» 4 5 b) : 0<a ∧ b=a+1 := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold recovery at *
  grind

end Talmud.CloakRecovery
