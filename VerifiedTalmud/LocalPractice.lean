import VerifiedTalmud.Catalog

namespace Talmud.LocalPractice
open Catalog
set_option autoImplicit false

def conflict (localView ruling : Person) (s : Prop) := localView=«rav» ∧ ruling=«shmuel-(amora)» ∧ s

theorem distinguish (p : Person) (s : Prop) (h : p=«rav» ∨ p=«shmuel-(amora)») (x : s) : ¬conflict p «shmuel-(amora)» s ↔ p=«shmuel-(amora)» := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold conflict at *
  grind

theorem two (p : Person) (x y : Prop) (h : conflict p «shmuel-(amora)» x) (k : y) : conflict p «shmuel-(amora)» y ∧ ¬conflict «shmuel-(amora)» «shmuel-(amora)» y ∧ p=«rav» := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold conflict at *
  grind

end Talmud.LocalPractice
