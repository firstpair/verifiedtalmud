import VerifiedTalmud.Catalog

namespace Talmud.VowRoles
open Catalog
set_option autoImplicit false

def coat (p : Person) (t e : Prop) := p=«rabbi-yirmeyah» ∧ ¬t ∨ p=«rebbi-yose-b-rebbu-abun» ∧ e

theorem difference (t e : Prop) : (coat «rabbi-yirmeyah» t e ↔ ¬coat «rebbi-yose-b-rebbu-abun» t e) ↔ (t ↔ e) := by
  have distinct : «rabbi-yirmeyah» ≠ «rebbi-yose-b-rebbu-abun» := by decide
  unfold coat at *
  grind

theorem joint (t e : Prop) : (coat «rabbi-yirmeyah» t e ∧ coat «rebbi-yose-b-rebbu-abun» t e) ↔ ¬t ∧ e := by
  have distinct : «rabbi-yirmeyah» ≠ «rebbi-yose-b-rebbu-abun» := by decide
  unfold coat at *
  grind

end Talmud.VowRoles
