import VerifiedTalmud.Catalog

namespace Talmud.PossessionBeforeSeparation
open Catalog
set_option autoImplicit false

def recovery (d s r c : Prop) := ((r ↔ d ∧ (s ∨ c)))

theorem constructive (d s r c : Prop) (x : recovery d s r c) (h : ¬s) : (r ↔ d ∧ c) := by
  unfold recovery at *
  grind

theorem change (d s r a : Prop) (x : recovery d s r True) (y : recovery d s a False) : (r≠a ↔ d ∧ ¬s) := by
  unfold recovery at *
  grind

end Talmud.PossessionBeforeSeparation
