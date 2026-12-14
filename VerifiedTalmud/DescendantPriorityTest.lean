import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 115b:2-3. Rav Huna transmits Rav’s rejection of joint inheritance by a daughter and a son’s daughter.
MODEL: Assume a positive estate distributed entirely between the two and a positive share for the son’s daughter in the elder’s argument. Test the prohibition of a positive joint split only.
-/
namespace Talmud.DescendantPriorityTest
open Catalog

def test (v w : Person) (e d g : Nat) := v=«rav-huna» ∧ w=«rav» ∧ (d+g=e ∧ ¬(0<d ∧ 0<g))

theorem criterion (e d g : Nat) (h : 0<g) :
    test «rav-huna» «rav» e d g ↔ d=0 ∧ g=e := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

theorem boundary (e d g : Nat) (h : test «rav-huna» «rav» e d g) (q : 0<e) :
    (d=e ↔ g=0) ∧ d≠g := by
  simp [test,«rav-huna»,«rav»] at * <;> grind

end Talmud.DescendantPriorityTest
