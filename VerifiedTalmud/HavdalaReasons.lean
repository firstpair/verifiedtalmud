import VerifiedTalmud.Catalog

namespace Talmud.HavdalaReasons
open Catalog
set_option autoImplicit false

def available (p : Person) (kiddush wine beer : Prop) :=
  p = «rav-zera» ∧ (wine ∨ (¬kiddush ∧ beer))

theorem travel (w b : Prop) :
    available «rav-zera» False w b ∧ ¬available «rav-zera» True w b ↔ b ∧ ¬w := by
  unfold available at *
  grind

theorem both (w b : Prop) : (∀ k : Prop, available «rav-zera» k w b) ↔ w := by
  constructor
  · intro h
    simpa [available] using h True
  · intro h k
    exact ⟨rfl,Or.inl h⟩

end Talmud.HavdalaReasons
