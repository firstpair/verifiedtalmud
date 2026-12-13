import VerifiedTalmud.Catalog

namespace Talmud.PloughingBaseline
open Catalog
set_option autoImplicit false

def extra (p : Person) (b n : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ (b<n)

theorem adjust (b n : Nat) (x : extra «rebbi-yose-b-rebbu-abun» b n) : (extra «rebbi-yose-b-rebbu-abun» (b+1) n ↔ b+1<n) ∧ (¬extra «rebbi-yose-b-rebbu-abun» (b+1) n ↔ n=b+1) := by
  unfold extra at *
  grind

theorem ordinary (n : Nat) : (extra «rebbi-yose-b-rebbu-abun» 1 n ∧ ¬extra «rebbi-yose-b-rebbu-abun» 2 n) ↔ n=2 := by
  unfold extra at *
  grind

end Talmud.PloughingBaseline
