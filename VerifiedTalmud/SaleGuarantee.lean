import VerifiedTalmud.Catalog

namespace Talmud.SaleGuarantee
open Catalog
set_option autoImplicit false

def valid (p : Person) (f g : Prop) := p=«shmuel-(amora)» ∧ (f ∨ g)

theorem second (f g : Prop) : (valid «shmuel-(amora)» f g ∧ ¬ valid «shmuel-(amora)» f False) ↔ ¬f ∧ g := by
  unfold valid at *
  grind

theorem document (f g d : Prop) : (valid «shmuel-(amora)» f d ∧ ¬ valid «shmuel-(amora)» f g) ↔ ¬f ∧ d ∧ ¬g := by
  unfold valid at *
  grind

end Talmud.SaleGuarantee
