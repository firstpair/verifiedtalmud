import VerifiedTalmud.Catalog

namespace Talmud.PriorTeruma
open Catalog
set_option autoImplicit false

def eat (p : Person) (e : Prop) := p=«rabbi-yochanan-b-napacha» ∨ p=«shmuel-(amora)» ∧ e

theorem gap (e : Prop) : eat «rabbi-yochanan-b-napacha» e ∧ ¬eat «shmuel-(amora)» e ↔ ¬e := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  unfold eat at *
  grind

theorem infer (p : Person) (e : Prop) (h : eat p e) (a : ¬e) : p=«rabbi-yochanan-b-napacha» ∧ eat p True ∧ ¬eat «shmuel-(amora)» e := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  unfold eat at *
  grind

end Talmud.PriorTeruma
