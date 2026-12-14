import VerifiedTalmud.Catalog

/-!
SOURCE: Horayot 5b:13. The single-tribe case excludes Rabbi Meir’s majority condition and points to Rabbi Shimon.
MODEL: Compare the two candidates under a High Court ruling. Use participating population and total population in the majority test, assuming one participating tribe.
-/
namespace Talmud.TribeMajorityAttribution
open Catalog

def test (v : Person) (n t : Nat) := 0<n ∧ n≤t ∧ (v=«shimon-bar-yochai» ∨ v=«rabbi-meir» ∧ t<2*n)

theorem criterion (n t : Nat) (q : test «shimon-bar-yochai» n t) :
    ¬test «rabbi-meir» n t ↔ n≤t-n := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

theorem boundary (n t k : Nat) (q : test «shimon-bar-yochai» n t) (h : test «rabbi-meir» n t) :
    ¬test «rabbi-meir» n (t+k) ↔ 2*n-t≤k ∧ 0<k := by
  simp [test,«rabbi-meir»,«shimon-bar-yochai»] at * <;> grind

end Talmud.TribeMajorityAttribution
