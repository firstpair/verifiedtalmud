import VerifiedTalmud.Catalog

namespace Talmud.PepperLoan
open Catalog
set_option autoImplicit false

def peppers (p : Person) (b n : Nat) := p=«shmuel-(amora)» ∧ (b=100 ∧ n=120)

theorem gift (b n : Nat) (h : peppers «shmuel-(amora)» b n) : n-b=20 ∧ 5*(n-b)=b := by
  unfold peppers at *
  grind

theorem separate (b n g : Nat) (h : peppers «shmuel-(amora)» b n) : (n-g=b ↔ g=20) ∧ (g<20 → b<n-g) := by
  unfold peppers at *
  grind

end Talmud.PepperLoan
