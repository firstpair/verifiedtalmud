import VerifiedTalmud.Catalog

namespace Talmud.LineageException
open Catalog
set_option autoImplicit false

def convert (p : Person) (k v f : Prop) := p=«rabbi-shimon-b-lakish» ∧ (k ∧ ¬v ∧ ¬f)

theorem refute (k v f : Prop) (h : convert «rabbi-shimon-b-lakish» k v f) : ¬(k ∧ ¬v → f) ∧ ¬(¬f → v) := by
  unfold convert at *
  grind

theorem restrict (k v f l : Prop) (h : convert «rabbi-shimon-b-lakish» k v f) (x : k ∧ ¬v ∧ l → f) : ¬l ∧ ¬(k → l) := by
  unfold convert at *
  grind

end Talmud.LineageException
