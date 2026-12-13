import VerifiedTalmud.Catalog

namespace Talmud.AnalogyRelease
open Catalog
set_option autoImplicit false

def available (p : Person) (t b a : Prop) := p=«rav-nachman-b-yaakov» ∧ ((t → b) ∧ (b → a))

theorem derivation (t b a : Prop) (x : available «rav-nachman-b-yaakov» t b a) (y : t) : b ∧ a := by
  unfold available at *
  grind

theorem necessity (t b a : Prop) (x : available «rav-nachman-b-yaakov» t b a) (y : ¬a) : ¬b ∧ ¬t := by
  unfold available at *
  grind

end Talmud.AnalogyRelease
