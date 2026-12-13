import VerifiedTalmud.Catalog

namespace Talmud.NestedRights
open Catalog
set_option autoImplicit false

def blocked (p : Person) (n s : Prop) := p=«shmuel-(amora)» ∧ ¬n ∨ s

theorem compare (n : Prop) : blocked «shmuel-(amora)» n True ∧ ¬blocked «shmuel-(amora)» n False ↔ n := by
  unfold blocked at *
  grind

theorem infer (n s : Prop) (h : blocked «shmuel-(amora)» n s) (k : ¬s) : ¬n ∧ blocked «shmuel-(amora)» n True := by
  unfold blocked at *
  grind

end Talmud.NestedRights
