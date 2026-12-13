import VerifiedTalmud.Catalog

namespace Talmud.MaternalInquiry
open Catalog
set_option autoImplicit false

def search (p : Person) (k d : Nat) := p=«rabbi-meir» ∧ (k≤4 ∧ d≤k)

theorem depth (k d : Nat) (x : search «rabbi-meir» k d) : d≤4 ∧ (search «rabbi-meir» k (d+1) ↔ d<k) := by
  unfold search at *
  grind

theorem extension (k d : Nat) (x : search «rabbi-meir» k d) : (search «rabbi-meir» (k+1) (d+1) ↔ k<4) ∧ search «rabbi-meir» 4 d := by
  unfold search at *
  grind

end Talmud.MaternalInquiry
