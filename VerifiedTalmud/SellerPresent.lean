import VerifiedTalmud.Catalog

namespace Talmud.SellerPresent
open Catalog
set_option autoImplicit false

def assignment (p : Person) (s a : Prop) := p=«shmuel-(amora)» ∧ (¬(s ↔ a))

theorem other (s a : Prop) (x : assignment «shmuel-(amora)» s a) (h : s) : ¬a ∧ ¬assignment «shmuel-(amora)» False a := by
  unfold assignment at *
  grind

theorem evidence : assignment «shmuel-(amora)» True False ∧ assignment «shmuel-(amora)» False True ∧ ¬assignment «shmuel-(amora)» True True := by
  unfold assignment at *
  grind

end Talmud.SellerPresent
