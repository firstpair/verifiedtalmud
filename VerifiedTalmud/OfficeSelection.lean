import VerifiedTalmud.Catalog

namespace Talmud.OfficeSelection
open Catalog
set_option autoImplicit false

def selection (k w c s : Prop) := ((k ∨ w ∨ c → s))

theorem exclusion (k w c s : Prop) (x : selection k w c s) (h : ¬s) : ¬k ∧ ¬w ∧ ¬c := by
  unfold selection at *
  grind

theorem expansion (k w c s : Prop) (x : k → s) : ¬selection k w c s ↔ ¬k ∧ (w ∨ c) ∧ ¬s := by
  unfold selection at *
  grind

end Talmud.OfficeSelection
