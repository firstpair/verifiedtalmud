import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 75b:6-7. Rabbi Yose bar Zevida offers a comparison. The reply distinguishes two sanctities on two bodies from two on one.
MODEL: Represent the cited precedent by one body for each sanctity. No general halakhic criterion is inferred.
-/
namespace Talmud.ElementCount
open Catalog

def test (v : Person) (bodies sanctities : Nat) := v=«rabbi-yose-b-zevida» ∧ bodies=sanctities

theorem contrast (b : Nat) (h : 0<b) (k : b≤2) :
    ¬test «rabbi-yose-b-zevida» b 2 ↔ b=1 := by
  simp [test] at * <;> omega

theorem aggregate (b s c t : Nat) (h : b≤s) (k : c≤t) :
    test «rabbi-yose-b-zevida» (b+c) (s+t) ↔ test «rabbi-yose-b-zevida» b s ∧ test «rabbi-yose-b-zevida» c t := by
  simp [test] at * <;> omega

end Talmud.ElementCount
