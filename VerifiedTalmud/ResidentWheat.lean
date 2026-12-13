import VerifiedTalmud.Catalog

namespace Talmud.ResidentWheat
open Catalog
set_option autoImplicit false

def residence (p : Person) (m : Nat) (c w : Prop) := p=«rebbi-yose-b-rebbu-abun» ∧ ((c ↔ 6≤m) ∧ (w ↔ 12≤m))

theorem gap (m : Nat) : residence «rebbi-yose-b-rebbu-abun» m True False ↔ 6≤m ∧ m<12 := by
  unfold residence at *
  grind

theorem arrival (m k : Nat) (x : residence «rebbi-yose-b-rebbu-abun» m True False) : (residence «rebbi-yose-b-rebbu-abun» (m+k) True True ↔ 12-m≤k) ∧ 12-m≤6 := by
  unfold residence at *
  grind

end Talmud.ResidentWheat
