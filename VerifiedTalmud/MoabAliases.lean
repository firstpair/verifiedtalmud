import VerifiedTalmud.Catalog

namespace Talmud.MoabAliases
open Catalog
set_option autoImplicit false

def pairing (p : Person) (r s : Prop) := (p=«rav» ∨ p=«shmuel-(amora)») ∧ (r ↔ ¬s)

theorem support (r s : Prop) (h : pairing «rav» r s) : (r ↔ ¬s) ∧ (pairing «shmuel-(amora)» s r) ∧ ¬pairing «rav» r r := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold pairing at *
  grind

theorem ambiguity (r s : Prop) (h : pairing «shmuel-(amora)» r s) : pairing «rav» (¬r) (¬s) ∧ ¬pairing «rav» (¬r) s := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold pairing at *
  grind

end Talmud.MoabAliases
