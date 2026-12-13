import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 2:9:4. The reported reply compares concerns about appearances in priest-to-Israel and Israel-to-Israel transactions.
MODEL: Test the argument that the second concern follows on analogy. Inputs are the respective appearance risks and a proposed bridge, not an independent ruling.
-/
namespace Talmud.AppearanceAtThreshing
open Catalog

def test (v w : Person) (p i b : Prop) := v=«rabbi-yose-b-chanina» ∧ w=«rabbi-yochanan-b-napacha» ∧ ((p ∧ b → i))

theorem criterion (p i : Prop) :
    test «rabbi-yose-b-chanina» «rabbi-yochanan-b-napacha» p i False ∧ ¬test «rabbi-yose-b-chanina» «rabbi-yochanan-b-napacha» p i True ↔ p ∧ ¬i := by
  simp [test,«rabbi-yose-b-chanina»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (p i b : Prop) (q : test «rabbi-yose-b-chanina» «rabbi-yochanan-b-napacha» p i b) (n : ¬i) :
    (p → ¬b) ∧ (b → ¬p) := by
  simp [test,«rabbi-yose-b-chanina»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.AppearanceAtThreshing
