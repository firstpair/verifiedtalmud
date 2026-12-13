import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 91b:15-16. Rabban Gamliel’s award of ten gold pieces illustrates a claim for losing the opportunity to perform a mitzva.
MODEL: Test additive accounting for identical awards, not a general legal tariff. Distinguish property loss from lost opportunity.
-/
namespace Talmud.DisplacedMitzva
open Catalog

def test (v : Person) (count property : Nat) := if v=«rabban-gamliel» then property+10*count else property

theorem recover (n p : Nat) :
    (test «rabban-gamliel» n p-p)/10=n ∧ (test «rabban-gamliel» n p=p ↔ n=0) := by
  simp [test] at * <;> omega

theorem indistinct (a b p q : Nat) (h : a≤b) :
    test «rabban-gamliel» a p=test «rabban-gamliel» b q ↔ p=q+10*(b-a) := by
  simp [test] at * <;> omega

end Talmud.DisplacedMitzva
