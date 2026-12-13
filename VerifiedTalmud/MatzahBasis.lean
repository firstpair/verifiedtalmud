import VerifiedTalmud.Catalog

namespace Talmud.MatzahBasis
open Catalog
set_option autoImplicit false

def matzah (p : Person) (l h g : Prop) := p=«rabbi-ila-jerusalem» ∧ ((l → h) ∧ (g → ¬h))

theorem exception (l h g : Prop) (x : matzah «rabbi-ila-jerusalem» l h g) (y : l) : h ∧ ¬g := by
  unfold matzah at *
  grind

theorem consistency (l g : Prop) : (matzah «rabbi-ila-jerusalem» l True g ∨ matzah «rabbi-ila-jerusalem» l False g) ↔ ¬(l ∧ g) := by
  unfold matzah at *
  grind

end Talmud.MatzahBasis
