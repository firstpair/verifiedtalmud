import VerifiedTalmud.Catalog

namespace Talmud.SubstitutionScope
open Catalog
set_option autoImplicit false

def exclude (p : Person) (r g : Prop) := p=«shmuel-(amora)» ∧ ¬r ∧ ¬g

theorem double (r g : Prop) : ¬exclude «shmuel-(amora)» r g ↔ r ∨ g := by
  unfold exclude at *
  grind

theorem equivalent (r g : Prop) (h : exclude «shmuel-(amora)» r g) : (r ↔ g) ∧ ¬exclude «shmuel-(amora)» (¬r) g ∧ ¬exclude «shmuel-(amora)» r (¬g) := by
  unfold exclude at *
  grind

end Talmud.SubstitutionScope
