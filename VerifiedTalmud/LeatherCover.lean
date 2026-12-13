import VerifiedTalmud.Catalog

namespace Talmud.LeatherCover
open Catalog
set_option autoImplicit false

def cover (s i : Prop) := (s ∧ i)

theorem hard (s i : Prop) (h : i) : ¬cover s i ↔ ¬s := by
  unfold cover at *
  grind

theorem limits (s i : Prop) : (cover s True ∧ ¬cover s i) ↔ s ∧ ¬i := by
  unfold cover at *
  grind

end Talmud.LeatherCover
