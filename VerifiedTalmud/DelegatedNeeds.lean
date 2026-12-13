import VerifiedTalmud.Catalog

namespace Talmud.DelegatedNeeds
open Catalog
set_option autoImplicit false

def covers (p : Person) (n d g : Prop) := p=«rav-ulla-b-rav-ilai» ∧ (n ∧ ¬d ∧ g)

theorem limited (n d g : Prop) (x : covers «rav-ulla-b-rav-ilai» n d g) : n ∧ ¬covers «rav-ulla-b-rav-ilai» n d False ∧ ¬covers «rav-ulla-b-rav-ilai» n True g := by
  unfold covers at *
  grind

theorem comparison (a b d g : Prop) : (covers «rav-ulla-b-rav-ilai» a d g ∧ ¬covers «rav-ulla-b-rav-ilai» b d g) ↔ a ∧ ¬b ∧ ¬d ∧ g := by
  unfold covers at *
  grind

end Talmud.DelegatedNeeds
