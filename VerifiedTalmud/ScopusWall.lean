import VerifiedTalmud.Catalog

namespace Talmud.ScopusWall
open Catalog
set_option autoImplicit false

def orientation (p : Person) (i w : Prop) := (p=«rabbi-yose-b-chalafta» ∧ i) ∨ (p=«rabbi-akiva» ∧ ¬w)

theorem gap (i w : Prop) : (¬(orientation «rabbi-yose-b-chalafta» i w ↔ orientation «rabbi-akiva» i w)) ↔ (i ↔ w) := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-akiva» := by decide
  unfold orientation at *
  grind

theorem shared (i w : Prop) (h : orientation «rabbi-yose-b-chalafta» i w ∨ orientation «rabbi-akiva» i w) : (orientation «rabbi-yose-b-chalafta» i w ↔ orientation «rabbi-akiva» i w) ↔ i ∧ ¬w := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «rabbi-akiva» := by decide
  unfold orientation at *
  grind

end Talmud.ScopusWall
