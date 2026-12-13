import VerifiedTalmud.Catalog

namespace Talmud.LevirConditions
open Catalog
set_option autoImplicit false

def condition (p : Person) (d e : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ (d ↔ e)

theorem contrary (d e a : Prop) (x : condition «rebbi-yose-b-rebbu-abun» d e) (y : condition «rebbi-yose-b-rebbu-abun» (¬d) a) : (a ↔ ¬e) ∧ ¬(a ∧ e) := by
  unfold condition at *
  grind

theorem infer (d e : Prop) (x : condition «rebbi-yose-b-rebbu-abun» d e) (y : ¬e) : ¬d ∧ condition «rebbi-yose-b-rebbu-abun» (¬d) True ∧ ¬ condition «rebbi-yose-b-rebbu-abun» d True := by
  unfold condition at *
  grind

end Talmud.LevirConditions
