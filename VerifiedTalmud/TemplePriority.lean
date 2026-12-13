import VerifiedTalmud.Catalog

namespace Talmud.TemplePriority
open Catalog
set_option autoImplicit false

def consistent (p : Person) (t o : Prop) := p=«rava» ∧ (t → ¬o)

theorem scope (t o : Prop) : consistent «rava» t o ∧ consistent «rava» t (¬o) ↔ ¬t := by
  unfold consistent at *
  grind

theorem extension (t o : Prop) (x : consistent «rava» t o) (a : t) : ¬o ∧ ¬consistent «rava» t True := by
  unfold consistent at *
  grind

end Talmud.TemplePriority
