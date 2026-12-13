import VerifiedTalmud.Catalog

namespace Talmud.GravyDisregard
open Catalog

/- SOURCE: Chullin 108a:7–9.
MODELING: Rava's account of Rabbi Yehuda sets aside the permitted like kind. Use the printed predominance comparison in units of food, assuming the other kind qualifies, as in the thin gravy response. Do not extend the calculation to thick gravy or generalize to taste thresholds. -/

def test (p : Person) (bad : Nat) (other : Nat) := p=rava ∧ bad<other

def pooled (bad : Nat) (same : Nat) (other : Nat) := bad<same+other

theorem overcountInterval (bad : Nat) (same : Nat) (other : Nat) : pooled bad same other ∧ ¬test rava bad other ↔ other≤bad ∧ bad-other<same := by
  unfold test pooled at *
  grind

theorem lossTolerance (bad : Nat) (other : Nat) (removed : Nat) : test rava bad other → (test rava bad (other-removed) ↔ removed<other-bad) := by
  unfold test at *
  grind

end Talmud.GravyDisregard
