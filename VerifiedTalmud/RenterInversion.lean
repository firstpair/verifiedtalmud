import VerifiedTalmud.Catalog

namespace Talmud.RenterInversion
open Catalog
set_option autoImplicit false

def renter (p : Person) (r m j : Prop) := p=«rabbi-meir» ∧ ((m ↔ r) ∧ (j ↔ ¬r))

theorem version (r m j : Prop) (x : renter «rabbi-meir» r m j) : (m ↔ ¬j) ∧ (j → ¬r) := by
  unfold renter at *
  grind

theorem exchange (r m j : Prop) (x : renter «rabbi-meir» r m j) : renter «rabbi-meir» (¬r) j m ∧ ¬renter «rabbi-meir» (¬r) m j := by
  unfold renter at *
  grind

end Talmud.RenterInversion
