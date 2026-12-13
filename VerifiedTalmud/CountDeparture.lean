import VerifiedTalmud.Catalog

namespace Talmud.CountDeparture
open Catalog
set_option autoImplicit false

def adjust (p : Person) (n a b : Nat) := n>0 ∧ a+1=n ∧ (p=«rav» ∧ b=n+1 ∨ p=«shmuel-(amora)» ∧ b=n)

theorem gap (n a b u v : Nat) (h : adjust «rav» n a b) (y : adjust «shmuel-(amora)» n u v) : b-a=2 ∧ v-u=1 ∧ b+a=v+u+1 := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold adjust at *
  grind

theorem decisive (n a b : Nat) (h : adjust «shmuel-(amora)» n a b) : a<b ∧ b=a+1 ∧ a+b<n+n := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold adjust at *
  grind

end Talmud.CountDeparture
