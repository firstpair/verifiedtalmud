import VerifiedTalmud.Catalog

namespace Talmud.WidowVow
open Catalog
set_option autoImplicit false

def collection (p : Person) (o v : Prop) := p=«rabban-gamliel-hazaken-(i)» ∧ (o ∨ v)

theorem gain (o v : Prop) : (collection «rabban-gamliel-hazaken-(i)» o v ∧ ¬o) ↔ v ∧ ¬o := by
  unfold collection at *
  grind

theorem substitution (o v : Prop) (x : collection «rabban-gamliel-hazaken-(i)» o v) : (¬collection «rabban-gamliel-hazaken-(i)» False v ↔ o ∧ ¬v) ∧ (¬collection «rabban-gamliel-hazaken-(i)» o False ↔ v ∧ ¬o) := by
  unfold collection at *
  grind

end Talmud.WidowVow
