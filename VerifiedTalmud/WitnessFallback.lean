import VerifiedTalmud.Catalog

namespace Talmud.WitnessFallback
open Catalog
set_option autoImplicit false

/- Use the corrected exception and fallback reading. -/
def allocation (p : Person) (possible special ordinary : Prop) :=
  p = «rabbi-yose-b-chanina» ∧ (special ↔ possible) ∧ (ordinary ↔ ¬possible)

theorem exclusive (x s o : Prop) (h : allocation «rabbi-yose-b-chanina» x s o) :
    (s ∨ o) ∧ ¬(s ∧ o) := by
  unfold allocation at h
  grind

theorem refine_test (x y s o u v : Prop)
    (h : allocation «rabbi-yose-b-chanina» x s o)
    (k : allocation «rabbi-yose-b-chanina» (x ∧ y) u v) :
    (o → v) ∧ (s ∧ v ↔ x ∧ ¬y) ∧ (u → s) := by
  unfold allocation at h k
  grind

theorem same_branch (x y s o u v : Prop)
    (h : allocation «rabbi-yose-b-chanina» x s o)
    (k : allocation «rabbi-yose-b-chanina» y u v) :
    (o ↔ v) ↔ (s ↔ u) := by
  unfold allocation at h k
  grind

end Talmud.WitnessFallback
