import VerifiedTalmud.Catalog

namespace Talmud.MistakenRelease
open Catalog
set_option autoImplicit false

def mistake (p : Person) (m i v : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((m → ¬i) ∧ (m → v))

theorem challenge (m i v : Prop) (h : mistake «rabbi-shimon-b-lakish» m i v) (x : m) : v ∧ ¬(v → i) := by
  unfold mistake at *
  grind

theorem limit : mistake «rabbi-shimon-b-lakish» False False False ∧ mistake «rabbi-shimon-b-lakish» False False True := by
  unfold mistake at *
  grind

end Talmud.MistakenRelease
