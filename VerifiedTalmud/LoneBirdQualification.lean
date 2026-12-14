import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 9a:4-7. The discussion narrows Rabbi’s single-bird argument by excluding voluntary gifts and a birth offering accompanied by a lamb.
MODEL: Test a putative counterexample for being both obligatory and unaccompanied. Other offering requirements are fixed.
-/
namespace Talmud.LoneBirdQualification
open Catalog

def test (v : Person) (o : Prop) (b l : Nat) := v=«rabi» ∧ (o ∧ b=1 ∧ l=0)

theorem criterion (o : Prop) (b l : Nat) (q : b+l=1) :
    test «rabi» o b l ↔ o ∧ 0<b := by
  simp [test] at * <;> grind

theorem boundary (o : Prop) (l : Nat) :
    ¬test «rabi» True 1 l ∧ ¬test «rabi» o 1 0 ↔ 0<l ∧ ¬o := by
  simp [test] at * <;> grind

end Talmud.LoneBirdQualification
