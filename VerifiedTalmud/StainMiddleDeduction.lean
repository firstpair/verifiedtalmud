import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 59a:4-8. Rabbi Yirmeya’s quantity question leads to the rejected proposal to deduct the explained measure in the middle.
MODEL: With unit g, take the larger case t beyond two units. Remove one g as explained and split the residue into l and r. This is the arithmetic of the objection rather than a ritual ruling.
-/
namespace Talmud.StainMiddleDeduction
open Catalog

def test (v : Person) (g t l r : Nat) := v=«rabbi-yirmeyah» ∧ (0<g ∧ 2*g<t ∧ g+l+r=t)

theorem criterion (g t l r : Nat) (q : test «rabbi-yirmeyah» g t l r) :
    g<l+r ∧ (g<2*l ∨ g<2*r) := by
  simp [test] at * <;> grind

theorem boundary (g t l r : Nat) (q : test «rabbi-yirmeyah» g t l r) (h : l<g) (k : r<g) :
    0<l ∧ 0<r ∧ t+2≤3*g := by
  simp [test] at * <;> grind

end Talmud.StainMiddleDeduction
