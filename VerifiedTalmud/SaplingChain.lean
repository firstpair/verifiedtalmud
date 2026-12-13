import VerifiedTalmud.Catalog

namespace Talmud.SaplingChain
open Catalog
set_option autoImplicit false

def again (p : Person) (s o : Prop) := p=«rabbi-yochanan-b-napacha» ∧ s ∧ o

theorem chain (s o a : Prop) (x : again «rabbi-yochanan-b-napacha» s o) : (again «rabbi-yochanan-b-napacha» (again «rabbi-yochanan-b-napacha» s o) a ↔ a) ∧ ¬again «rabbi-yochanan-b-napacha» (again «rabbi-yochanan-b-napacha» s False) a := by
  unfold again at *
  grind

theorem order (s o a : Prop) : again «rabbi-yochanan-b-napacha» (again «rabbi-yochanan-b-napacha» s o) a ↔ again «rabbi-yochanan-b-napacha» (again «rabbi-yochanan-b-napacha» s a) o := by
  unfold again at *
  grind

end Talmud.SaplingChain
