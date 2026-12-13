import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 63b:1-4. The Gemara distinguishes dating impurity from dating discovery under Rabbi Eliezer’s seven-day rule.
MODEL: Compare the two readings before the stated resolution. Use a term longer than seven and discovery no earlier than onset, before shaving.
-/
namespace Talmud.DiscoveryTiming
open Catalog

def test (v : Person) (term date : Nat) := if v=«rabbi-eliezer-b-hyrcanus» ∧ term≤date then 7 else term

theorem crossing (n a d : Nat) (h : 7<n) (k : a≤d) :
    test «rabbi-eliezer-b-hyrcanus» n d<test «rabbi-eliezer-b-hyrcanus» n a ↔ a<n ∧ n≤d := by
  simp [test] at * <;> grind

theorem amount (n a d : Nat) (h : a<n) (k : n≤d) :
    test «rabbi-eliezer-b-hyrcanus» n a-test «rabbi-eliezer-b-hyrcanus» n d=n-7 := by
  simp [test,k,Nat.not_le.mpr h]

end Talmud.DiscoveryTiming
