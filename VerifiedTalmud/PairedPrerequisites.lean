import VerifiedTalmud.Catalog

namespace Talmud.PairedPrerequisites
open Catalog
set_option autoImplicit false

def grounds (d l : Prop) := (d ∧ l)

theorem oneMissing (d l : Prop) : (¬ grounds d l ∧ (d ∨ l)) ↔ (d ↔ ¬l) := by
  unfold grounds at *
  grind

theorem evidence (d l : Prop) (x : ¬ grounds d l) : (grounds True l ↔ l) ∧ (grounds d True ↔ d) ∧ ¬(grounds True l ∧ grounds d True) := by
  unfold grounds at *
  grind

end Talmud.PairedPrerequisites
