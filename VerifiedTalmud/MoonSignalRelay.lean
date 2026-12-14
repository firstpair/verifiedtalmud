import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 22b:12-13. The chain from the Mount of Olives to Beit Baltin proceeds by visible handoffs.
MODEL: Treat each of four links as taking at least one discrete step. Stop at Beit Baltin before its further signaling.
-/
namespace Talmud.MoonSignalRelay
open Catalog

def test (a b c d e : Nat) := a<b ∧ b<c ∧ c<d ∧ d<e

theorem criterion (a b c d e : Nat) (q : test a b c d e) :
    a+4≤e ∧ (e=a+4 → c=a+2) := by
  simp [test] at * <;> grind

theorem boundary (a b c d e x : Nat) (q : test a b c d e) :
    test a b (c+x) d e ↔ x<d-c := by
  simp [test] at * <;> grind

end Talmud.MoonSignalRelay
