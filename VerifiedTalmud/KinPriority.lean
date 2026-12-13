import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 21a:17-18. Rav Naḥman bar Yitzḥak explains preferential redemption by closeness of kin.
MODEL: Rank eligible relatives with smaller numbers closer, allowing ties. Eligibility itself is not inferred.
-/
namespace Talmud.KinPriority
open Catalog

def test (v : Person) (first second : Nat) := v=«rav-nahman-b-yitzhak» ∧ first<second

theorem chain (a b c : Nat) (h : test «rav-nahman-b-yitzhak» a b) (k : test «rav-nahman-b-yitzhak» b c) :
    test «rav-nahman-b-yitzhak» a c ∧ a+2≤c := by
  simp [test] at * <;> omega

theorem tie (a b : Nat) :
    (¬test «rav-nahman-b-yitzhak» a b ∧ ¬test «rav-nahman-b-yitzhak» b a) ↔ a=b := by
  simp [test] at * <;> omega

end Talmud.KinPriority
