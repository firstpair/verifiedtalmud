import VerifiedTalmud.Catalog

namespace Talmud.InterestedAgent
open Catalog
set_option autoImplicit false

def witnesses (p : Person) (n a : Nat) (m : Prop) := p=«rebbi-abun-b-rebbi-hiyya» ∧ (2≤n ∨ (¬m ∧ 2≤n+a))

theorem money (n a : Nat) : (witnesses «rebbi-abun-b-rebbi-hiyya» n a False ∧ ¬witnesses «rebbi-abun-b-rebbi-hiyya» n a True) ↔ n<2 ∧ 2≤n+a := by
  unfold witnesses at *
  grind

theorem replace (n a : Nat) (x : witnesses «rebbi-abun-b-rebbi-hiyya» n a False) : (witnesses «rebbi-abun-b-rebbi-hiyya» (n+1) a True ↔ 1≤n) ∧ (witnesses «rebbi-abun-b-rebbi-hiyya» n a True ∨ 2-n≤a) := by
  unfold witnesses at *
  grind

end Talmud.InterestedAgent
