import VerifiedTalmud.Catalog

namespace Talmud.SacredException
open Catalog
set_option autoImplicit false

def restriction (p : Person) (s c : Prop) := p=«zeiri» ∧ (s ∨ c)

theorem resolution (s c : Prop) : (restriction «zeiri» s c ∧ ¬c) ↔ s ∧ ¬c := by
  unfold restriction at *
  grind

theorem independence (s : Prop) : (restriction «zeiri» s True ∧ restriction «zeiri» s False) ↔ s := by
  unfold restriction at *
  grind

end Talmud.SacredException
