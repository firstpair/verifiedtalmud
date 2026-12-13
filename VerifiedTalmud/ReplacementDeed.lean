import VerifiedTalmud.Catalog

namespace Talmud.ReplacementDeed
open Catalog
set_option autoImplicit false

def collect (p : Person) (g e : Prop) := p=«rav-ashi» ∧ g ∧ ¬e

theorem omission (g e : Prop) : ¬collect «rav-ashi» g e ∧ ¬e ↔ ¬g ∧ ¬e := by
  unfold collect at *
  grind

theorem contrast (g : Prop) : collect «rav-ashi» g False ∧ ¬collect «rav-ashi» g True ↔ g := by
  unfold collect at *
  grind

end Talmud.ReplacementDeed
