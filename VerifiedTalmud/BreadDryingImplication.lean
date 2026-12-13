import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 4b:7. Rabbi Abbahu likens eating bread without drying the hands to eating impure bread.
MODEL: Test only the scope of the one-way comparison after washing. Mark eating bread b, drying d and application of the comparison i. Do not infer actual impurity or its converse.
-/
namespace Talmud.BreadDryingImplication
open Catalog

def test (v : Person) (b d i : Prop) := v=«rabbi-abahu» ∧ ((b ∧ ¬d → i))

theorem criterion (b d : Prop) :
    ¬test «rabbi-abahu» b d False ↔ b ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (b i : Prop) (q : b) :
    test «rabbi-abahu» b True i ∧ (test «rabbi-abahu» b False i ↔ i) := by
  simp [test] at * <;> grind

end Talmud.BreadDryingImplication
