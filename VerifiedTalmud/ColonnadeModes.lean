import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 6a:8. Ben Azzai exempts carrying through the colonnade in either direction but agrees for throwing and passing.
MODEL: Assume the route and domains in the baraita. Count distinct qualifying transfers by mode.
-/
namespace Talmud.ColonnadeModes
open Catalog

def test (v : Person) (outward inward thrown passed : Nat) := if v=«shimon-b-azzai» then thrown+passed else outward+inward+thrown+passed

theorem gap (a b c d : Nat) :
    a+b+c+d-test «shimon-b-azzai» a b c d=a+b := by
  simp [test] at * <;> omega

theorem transfer (a b c d k : Nat) (h : k≤a) :
    test «shimon-b-azzai» (a-k) b (c+k) d=test «shimon-b-azzai» a b c d+k ∧ (a-k)+b+(c+k)+d=a+b+c+d := by
  simp [test] at * <;> omega

end Talmud.ColonnadeModes
