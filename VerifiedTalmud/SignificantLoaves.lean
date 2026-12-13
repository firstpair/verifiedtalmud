import VerifiedTalmud.Catalog

namespace Talmud.SignificantLoaves
open Catalog
set_option autoImplicit false

def significant (p : Person) (s b : Prop) := p=«rabbi-akiva» ∧ (s ∨ b)

theorem loaf (s b : Prop) : (significant «rabbi-akiva» s b ∧ ¬s) ↔ b ∧ ¬s := by
  unfold significant at *
  grind

theorem mixture (s b t : Prop) : (significant «rabbi-akiva» s b ∧ ¬significant «rabbi-akiva» s t) ↔ ¬s ∧ b ∧ ¬t := by
  unfold significant at *
  grind

end Talmud.SignificantLoaves
