import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 2:1:7. Rabbi Yohanan accepts either hand after vessel sanctification while the competing account insists on the right hand.
MODEL: Compare compliance with the two tests for a consecrated handful. The flags mark vessel sanctification, right-hand use and application of the stricter condition. Assume either stated route and leave the analogy to ash removal open.
-/
namespace Talmud.ConsecratedHandChoice
open Catalog

def test (v : Person) (c r s : Prop) := v=«rabbi-yochanan-b-napacha» ∧ (c ∧ (s → r))

theorem criterion (c r : Prop) :
    test «rabbi-yochanan-b-napacha» c r False ∧ ¬test «rabbi-yochanan-b-napacha» c r True ↔ c ∧ ¬r := by
  simp [test] at * <;> grind

theorem boundary (c r s : Prop) (h : test «rabbi-yochanan-b-napacha» c r s) :
    (test «rabbi-yochanan-b-napacha» c (¬r) s ↔ ¬s) ∧ ¬test «rabbi-yochanan-b-napacha» (¬c) r s := by
  simp [test] at * <;> grind

end Talmud.ConsecratedHandChoice
