import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 71b:13-16. Rav Naḥman distinguishes a partial obligation from one already adjudicated before inheritance.
MODEL: Use two equal shares, measured in half-ox units. Compare only the disputed fivefold component.
-/
namespace Talmud.VestingBeforeDivision
open Catalog

def test (v : Person) (prior : Bool) (shares : Nat) := if v=«rav-nachman-b-yaakov» ∧ (prior=true ∨ shares=2) then 5*shares else 0

theorem timing (s : Nat) (h : s≤2) :
    test «rav-nachman-b-yaakov» true s≠test «rav-nachman-b-yaakov» false s ↔ s=1 := by
  simp [test] at * <;> grind

theorem preserve :
    2*test «rav-nachman-b-yaakov» true 1=test «rav-nachman-b-yaakov» false 2 ∧ 2*test «rav-nachman-b-yaakov» false 1<test «rav-nachman-b-yaakov» false 2 := by
  simp [test] at * <;> omega

end Talmud.VestingBeforeDivision
