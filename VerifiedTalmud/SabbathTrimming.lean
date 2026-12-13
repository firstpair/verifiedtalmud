import VerifiedTalmud.Catalog

namespace Talmud.SabbathTrimming
open Catalog
set_option autoImplicit false

def rest (p : Person) (l v t : Prop) := p=«rav-huna» ∧ ((l ∨ v) ∧ (l → ¬t))

theorem derive (l v t : Prop) (x : rest «rav-huna» l v t) (q : t) : v ∧ ¬l := by
  unfold rest at *
  grind

theorem dependence (t : Prop) : (rest «rav-huna» True False t ∧ rest «rav-huna» False True t) ↔ ¬t := by
  unfold rest at *
  grind

end Talmud.SabbathTrimming
