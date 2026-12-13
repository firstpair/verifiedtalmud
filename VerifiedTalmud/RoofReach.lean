import VerifiedTalmud.Catalog

namespace Talmud.RoofReach
open Catalog
set_option autoImplicit false

def carry (p : Person) (v : Prop) (a d : Nat) := d≤4 ∨ p=«rav» ∧ v ∨ p=«shmuel-(amora)» ∧ a≤2

theorem diverge (v : Prop) (a d : Nat) : (carry «rav» v a d ∧ ¬ carry «shmuel-(amora)» v a d) ↔ 4<d ∧ v ∧ 2<a := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold carry at *
  grind

theorem small (v : Prop) (a d : Nat) (x : a≤2) (y : v) : carry «shmuel-(amora)» v a d ∧ carry «rav» v a d := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold carry at *
  grind

end Talmud.RoofReach
