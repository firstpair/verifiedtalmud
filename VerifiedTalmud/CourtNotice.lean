import VerifiedTalmud.Catalog

namespace Talmud.CourtNotice
open Catalog
set_option autoImplicit false

def notice (k j r : Prop) := (¬(k ∧ j) ∧ (k → ¬r) ∧ (j → r))

theorem source (k j r : Prop) (h : notice k j r) (a : k ∨ j) : (r ↔ j) ∧ (¬r ↔ k) := by
  unfold notice at *
  grind

theorem textOnly : ¬∃ r : Prop, notice True False r ∧ notice False True r := by
  unfold notice at *
  grind

end Talmud.CourtNotice
