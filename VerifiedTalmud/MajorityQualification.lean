import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 13b:3-4. The Gemara qualifies the generalization transmitted by Rav Nahman when faced with observed exceptions.
MODEL: Count exceptions e within a hypothetical population n. Use the stronger reading in the explanation that the complement is a strict majority. No population estimate or extension outside the argument is assumed.
-/
namespace Talmud.MajorityQualification
open Catalog

def test (v : Person) (e n : Nat) := v=«rav-nachman-b-yaakov» ∧ (e≤n ∧ e<n-e)

theorem criterion (e n : Nat) (q : test «rav-nachman-b-yaakov» e n) (h : 0<e) :
    3≤n ∧ 2*e+1≤n := by
  simp [test] at * <;> grind

theorem boundary (e n k : Nat) (q : test «rav-nachman-b-yaakov» e n) :
    test «rav-nachman-b-yaakov» (e+k) (n+k) ↔ k<n-2*e := by
  simp [test] at * <;> omega

end Talmud.MajorityQualification
