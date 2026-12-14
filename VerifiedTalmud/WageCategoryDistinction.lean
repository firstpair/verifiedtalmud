import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 5:1:3. Rabbi Zeira restricts the teaching to permitted produce and Rabbi Yohanan’s report invokes a special penalty for libation wine.
MODEL: Test the proposed grounds for restricted wages independently, without equating the two kinds of restriction.
-/
namespace Talmud.WageCategoryDistinction
open Catalog

def test (v : Person) (p i u : Prop) := v=«rav-zera» ∧ p ∧ u ∨ v=«rabbi-yochanan-b-napacha» ∧ i

theorem criterion (p i u : Prop) :
    test «rav-zera» p i u ∧ ¬test «rabbi-yochanan-b-napacha» p i u ↔ p ∧ u ∧ ¬i := by
  simp [test,«rav-zera»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (p i u : Prop) :
    test «rabbi-yochanan-b-napacha» p i u ∧ ¬test «rav-zera» p i u ↔ i ∧ (¬p ∨ ¬u) := by
  simp [test,«rav-zera»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.WageCategoryDistinction
