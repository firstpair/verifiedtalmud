import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 14a:16. Rabbi Yehuda HaNasi and Rabbi Hiyya classify the discovery on the previously unchecked cloth differently.
MODEL: For the stated box and next-day finding, model two alternative grounds for impurity, definite status and a stain, without deriving further legal effects.
-/
namespace Talmud.UncheckedClothBasis
open Catalog

def test (v : Person) (d s : Prop) := v=«rabi» ∧ d ∧ ¬s ∨ v=«rabbi-chiyya» ∧ s ∧ ¬d

theorem criterion (d s : Prop) :
    test «rabi» d s ∨ test «rabbi-chiyya» d s ↔ (d ∨ s) ∧ ¬(d ∧ s) := by
  simp [test,«rabi»,«rabbi-chiyya»] at * <;> grind

theorem boundary (d s : Prop) (h : test «rabi» d s ∨ test «rabbi-chiyya» d s) :
    (d ∨ s) ∧ (test «rabi» d s ↔ ¬test «rabbi-chiyya» d s) := by
  simp [test,«rabi»,«rabbi-chiyya»] at * <;> grind

end Talmud.UncheckedClothBasis
