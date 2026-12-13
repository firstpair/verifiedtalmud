import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 41a:5-8. Rabba considers three assessments. Rav Ashi objects and proposes three actual cases of endangerment.
MODEL: Compare abstract evidence counts under the two proposals, taking actual cases as a subset of the assessed record. No final determination.
-/
namespace Talmud.StatusEvidence
open Catalog

def test (v : Person) (assessed actual : Nat) := actual≤assessed ∧ 3≤(if v=«rabbah-b-nachmani» then assessed else actual)

theorem gap (a b : Nat) :
    (test «rabbah-b-nachmani» a b ∧ ¬test «rav-ashi» a b) ↔ 3≤a ∧ b≤2 := by
  simp [test,«rabbah-b-nachmani»,«rav-ashi»] at * <;> omega

theorem repair (a b k : Nat) (h : test «rabbah-b-nachmani» a b) :
    test «rav-ashi» a (b+k) ↔ 3-b≤k ∧ k≤a-b := by
  simp [test,«rabbah-b-nachmani»,«rav-ashi»] at * <;> omega

end Talmud.StatusEvidence
