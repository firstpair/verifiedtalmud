import VerifiedTalmud.Catalog

namespace Talmud.PriceDenominator
open Catalog
set_option autoImplicit false

def compensation (p : Person) (paid due : Nat) :=
  (p = «rav» ∧ paid=4*due) ∨ (p = «shmuel-(amora)» ∧ paid=3*due)

theorem value (n x y : Nat) (a : compensation «rav» n x) (b : compensation «shmuel-(amora)» n y) :
    n+x=5*x ∧ n+y=4*y ∧ 4*x=3*y := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold compensation at *
  grind

theorem difference (n x y : Nat) (a : compensation «rav» n x) (b : compensation «shmuel-(amora)» n y) :
    x ≤ y ∧ 12*(y-x)=n := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold compensation at *
  grind

end Talmud.PriceDenominator
