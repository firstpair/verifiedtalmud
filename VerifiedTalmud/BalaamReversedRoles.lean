import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 106a:7. Abba bar Kahana explains Balaam’s reversal of the two peoples as displacing the curse.
MODEL: Compare an ordered speaker-intended pair with the pair spoken after exchanging roles. Party labels are arbitrary.
-/
namespace Talmud.BalaamReversedRoles
open Catalog

def test (v : Person) (speaker : Person) (actor target saidActor saidTarget : Nat) := v=«rebbi-abba-b-kahana» ∧ speaker=«balaam» ∧ actor=saidTarget ∧ target=saidActor

theorem criterion (a b c d : Nat) (_h : test «rebbi-abba-b-kahana» «balaam» a b c d) :
    (a=c ∨ b=d) ↔ a=b := by
  simp [test,«rebbi-abba-b-kahana»,«balaam»] at * <;> grind

theorem boundary (a b c d e f : Nat) (_h : test «rebbi-abba-b-kahana» «balaam» a b c d) (_k : test «rebbi-abba-b-kahana» «balaam» c d e f) :
    e=a ∧ f=b := by
  simp [test,«rebbi-abba-b-kahana»,«balaam»] at * <;> grind

end Talmud.BalaamReversedRoles
