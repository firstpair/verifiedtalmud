import VerifiedTalmud.Catalog

namespace Talmud.HouseGiftInclusion
open Catalog
set_option autoImplicit false

def route (p : Person) (g e : Prop) := p=«rav-pappa» ∧ (¬g ∨ e)

theorem exception (g : Prop) : (route «rav-pappa» g True ∧ ¬route «rav-pappa» g False) ↔ g := by
  unfold route at *
  grind

theorem locality (g e : Prop) (x : route «rav-pappa» g e) (y : ¬route «rav-pappa» g False) : g ∧ e ∧ route «rav-pappa» False False := by
  unfold route at *
  grind

end Talmud.HouseGiftInclusion
