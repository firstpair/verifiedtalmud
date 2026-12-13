import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 49b:3-4. Rav Nahman transmits Samuel’s distinction between prayer and grace and explicitly offers his own reason.
MODEL: Test the proposed dependence of repetition on obligatory participation. Let p and g stand for obligatory prayer and obligatory eating, x and y the resulting repetitions. The hypothesis concerns the New Moon omission only.
-/
namespace Talmud.NewMoonPrayerReason
open Catalog

def test (v w : Person) (p g x y : Prop) := v=«rav-nachman-b-yaakov» ∧ w=«shmuel-(amora)» ∧ ((p ↔ x) ∧ (g ↔ y))

theorem criterion (p g : Prop) :
    test «rav-nachman-b-yaakov» «shmuel-(amora)» p g True False ↔ p ∧ ¬g := by
  simp [test,«rav-nachman-b-yaakov»,«shmuel-(amora)»] at * <;> grind

theorem boundary (p g x y : Prop) (q : test «rav-nachman-b-yaakov» «shmuel-(amora)» p g x y) :
    (x ↔ y) ↔ (p ↔ g) := by
  simp [test,«rav-nachman-b-yaakov»,«shmuel-(amora)»] at * <;> grind

end Talmud.NewMoonPrayerReason
