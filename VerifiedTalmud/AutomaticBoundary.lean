import VerifiedTalmud.Catalog

namespace Talmud.AutomaticBoundary
open Catalog
set_option autoImplicit false

def automatic (p : Person) (a c : Prop) := p=«rav-shesha-b-rav-idi» ∧ (¬a ∨ c)

theorem exception (a c : Prop) : (automatic «rav-shesha-b-rav-idi» a c ∧ a) ↔ a ∧ c := by
  unfold automatic at *
  grind

theorem distinguish (a c : Prop) : ((automatic «rav-shesha-b-rav-idi» a c ↔ automatic «rav-shesha-b-rav-idi» (¬a) c) ↔ c) := by
  unfold automatic at *
  grind

end Talmud.AutomaticBoundary
