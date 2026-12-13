import VerifiedTalmud.Catalog

namespace Talmud.LooseStraps
open Catalog
set_option autoImplicit false

def permits (reporter : Person) (two loose : Prop) :=
  (reporter = «rebbi-yose-b-rebbu-abun» ∧ two ∧ loose) ∨
  (reporter ≠ «rebbi-yose-b-rebbu-abun» ∧ ¬two)

theorem separate (q : Person) (h : q ≠ «rebbi-yose-b-rebbu-abun») (l : Prop) :
    (permits «rebbi-yose-b-rebbu-abun» True l ∧ ¬permits q True l) ↔ l := by
  unfold permits at *
  grind

theorem variants (a b : Prop) :
    (permits «rebbi-yose-b-rebbu-abun» True a ↔ permits «rebbi-yose-b-rebbu-abun» True b) ↔ (a ↔ b) := by
  unfold permits at *
  grind

end Talmud.LooseStraps
