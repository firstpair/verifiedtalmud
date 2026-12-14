import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 17a:22-23. Resh Lakish compares entry and release using equal totals for the anagrams.
MODEL: Use a common additive valuation of the three letters in their two orders. Test whether both totals can remain 248 when one letter changes in release.
-/
namespace Talmud.BanReleaseValueSymmetry
open Catalog

def test (v : Person) (h r m x : Nat) := v=«rabbi-shimon-b-lakish» ∧ (h+r+m=248 ∧ r+x+m=248)

theorem criterion (h r m x : Nat) (p : test «rabbi-shimon-b-lakish» h r m x) :
    x=h ∧ h≤248-m := by
  simp [test] at * <;> grind

theorem boundary (h r m k : Nat) (p : test «rabbi-shimon-b-lakish» h r m h) :
    test «rabbi-shimon-b-lakish» (h+k) (r-k) m (h+k) ↔ k≤r := by
  simp [test] at * <;> grind

end Talmud.BanReleaseValueSymmetry
