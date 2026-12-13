import VerifiedTalmud.Catalog

namespace Talmud.FlameCreation
open Catalog
set_option autoImplicit false

def comparison (p : Person) (b h f c : Prop) := p=«todos» ∧ ((b → h) ∧ (h ∧ f → c))

theorem derive (b h f c : Prop) (x : comparison «todos» b h f c) (y : b) (z : f) : h ∧ c := by
  unfold comparison at *
  grind

theorem limit (b h f c : Prop) (x : comparison «todos» b h f c) (y : ¬c) : ¬b ∨ ¬f := by
  unfold comparison at *
  grind

end Talmud.FlameCreation
