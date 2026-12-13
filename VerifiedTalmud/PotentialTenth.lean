import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 59a:5-7. Rava’s fit-to-reach-ten exemption undercuts an inference from exemption to actual designation of the tenth.
MODEL: Count a prefix and animals then available. Later loss does not rewrite the initial capacity.
-/
namespace Talmud.PotentialTenth
open Catalog

def test (v : Person) (prefixCount available : Nat) := v=«rava» ∧ 10≤prefixCount+available

theorem remaining (n : Nat) :
    test «rava» 9 n ↔ 1≤n := by
  simp [test] at * <;> omega

theorem loss (p a n : Nat) (h : test «rava» p a) (k : n≤a) :
    ¬test «rava» p (a-n) ↔ p+a-10<n := by
  simp [test] at * <;> omega

end Talmud.PotentialTenth
