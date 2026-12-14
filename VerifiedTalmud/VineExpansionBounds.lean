import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 34b:3-6. The expansive reading includes leaves and shoots but excludes the woody branch.
MODEL: Represent a collection of ordinary fruit, leaves or shoots, and woody branches by their presence. Ask if any member is covered without deciding quantity.
-/
namespace Talmud.VineExpansionBounds
open Catalog

def test (e f l _b : Prop) := f ∨ (e ∧ l)

theorem criterion (f l b : Prop) :
    test True f l b ∧ ¬test False f l b ↔ l ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (f l : Prop) :
    ¬test True f l True ∧ ¬test False f l True ↔ ¬f ∧ ¬l := by
  simp [test] at * <;> grind

end Talmud.VineExpansionBounds
