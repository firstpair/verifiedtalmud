import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 34b:7-10. The Sages read a closing detail as limiting the intervening generalization to fruit and its waste.
MODEL: Compare that construction to the explicitly proposed open generalization. Variables indicate fruit, fruit waste and presence of the final detail.
-/
namespace Talmud.VineDetailExpansion
open Catalog

def test (f r d : Prop) := ¬d ∨ f ∨ r

theorem criterion (f r : Prop) :
    test f r False ∧ ¬test f r True ↔ ¬f ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (f r : Prop) :
    test f r True ∧ ¬test f False True ↔ r ∧ ¬f := by
  simp [test] at * <;> grind

end Talmud.VineDetailExpansion
