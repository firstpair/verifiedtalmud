import VerifiedTalmud.Catalog

namespace Talmud.MilkTrade
open Catalog
set_option autoImplicit false

def evidence (f s c : Prop) := ((f → s ∨ c))

theorem provisions (f s c : Prop) (x : evidence f s c) (y : f) (z : ¬s) : c := by
  unfold evidence at *
  grind

theorem trade (f s : Prop) (x : f) : (evidence f s False ∧ evidence f s True) ↔ s := by
  unfold evidence at *
  grind

end Talmud.MilkTrade
