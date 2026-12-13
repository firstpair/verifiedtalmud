import VerifiedTalmud.Catalog

namespace Talmud.CoatCounts
open Catalog
set_option autoImplicit false

def coats (p : Person) (n c : Nat) := p=«rabbi-yose-b-chalafta» ∧ (0<n ∧ n≤c)

theorem gap (n c : Nat) (x : coats «rabbi-yose-b-chalafta» n c) : (c<2*n ↔ c-n<n) ∧ (2*n≤c → coats «rabbi-yose-b-chalafta» n (c-n)) := by
  unfold coats at *
  grind

theorem hundred (c : Nat) : (coats «rabbi-yose-b-chalafta» 100 c ∧ c<200) ↔ 100≤c ∧ c-100≤99 := by
  unfold coats at *
  grind

end Talmud.CoatCounts
