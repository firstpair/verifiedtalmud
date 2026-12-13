import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 52a:11-12. The reply on Rav’s behalf distinguishes opposing ribs from the majority-on-one-side test.
MODEL: For equal-sized rows count disjoint positions, with no corresponding pair in the majority case. Contrast an aligned pair with similarly sized nonaligned samples by recording whether the two sets overlap. Use only the disjoint implication.
-/
namespace Talmud.OppositeRibDistinction
open Catalog

def test (v : Person) (n a b : Nat) := v=«rav» ∧ (a+b≤n)

theorem criterion (n a b : Nat) (h : test «rav» n a b) (q : n<2*a) :
    2*b<n ∧ b<a := by
  simp [test] at * <;> grind

theorem boundary (n a b : Nat) (h : n≤2*a) (q : n<2*b) :
    ¬test «rav» n a b ∧ 0<a+b-n := by
  simp [test] at * <;> grind

end Talmud.OppositeRibDistinction
