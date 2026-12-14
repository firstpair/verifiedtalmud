import VerifiedTalmud.Catalog

namespace Talmud.PaschalSurplus
open Catalog
set_option autoImplicit false

def reply (m s f : Prop) := ((s → m) ∧ (m → f))

theorem afterward (m s f : Prop) (x : reply m s f) (y : s) : f ∧ m := by
  unfold reply at *
  grind

theorem earlier : reply True False True ∧ reply False False False := by
  unfold reply at *
  grind

end Talmud.PaschalSurplus
