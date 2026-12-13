import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 2a:14-16. Excluding Joshua and Caleb leaves ten in the congregation used twice for the court.
MODEL: Use twelve original members and one subtraction per named exception, then compare margins of one and two starting from ten apiece.
-/
namespace Talmud.SpyExclusionPanel
open Catalog

def test (v w : Person) (a b : Nat) := v=«joshua» ∧ w=«caleb» ∧ (10≤a ∧ 10≤b ∧ a+b=2*(12-2)+3)

theorem criterion (a b : Nat) (h : test «joshua» «caleb» a b) :
    a≠b ∧ (a>b ∨ b>a) := by
  simp [test,«joshua»,«caleb»] at * <;> grind

theorem boundary (a b : Nat) (h : test «joshua» «caleb» a b) (q : a≥b+2) :
    a=13 ∧ b=10 := by
  simp [test,«joshua»,«caleb»] at * <;> grind

end Talmud.SpyExclusionPanel
