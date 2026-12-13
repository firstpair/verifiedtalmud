import VerifiedTalmud.Catalog

namespace Talmud.SavedFig
open Catalog
set_option autoImplicit false

def ledger (p : Person) (batches retained eaten : Nat) :=
  p = «rabbi-yose-b-chalafta» ∧ retained = 0 ∧ eaten + batches + retained = 100*batches

theorem balance (n k e : Nat) : ledger «rabbi-yose-b-chalafta» n k e ↔ k = 0 ∧ e = 99*n := by
  simp [ledger]
  omega

theorem saving_gap (n k e other : Nat) (a : ledger «rabbi-yose-b-chalafta» n k e)
    (saved : other + n + n = 100*n) :
    e = other + n ∧ (e = other ↔ n = 0) := by
  unfold ledger at a
  omega

end Talmud.SavedFig
