import VerifiedTalmud.Catalog

namespace Talmud.TwoFathersArgument
open Catalog
set_option autoImplicit false

def possible (s c : Prop) := (s ∨ c)

theorem both (c : Prop) : (possible True False ∧ possible False c) ↔ c := by
  unfold possible at *
  grind

theorem divorce (s c : Prop) (x : ¬s → c) : possible s c ∧ ¬(¬s ∧ ¬c) := by
  unfold possible at *
  grind

end Talmud.TwoFathersArgument
