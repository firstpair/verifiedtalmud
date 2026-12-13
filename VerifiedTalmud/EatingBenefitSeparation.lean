import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 57b:10. Rabbi Shimon ben Yehuda separates eating from other benefit for meat and milk.
MODEL: Consider an otherwise lawful use and compare the consumption bar with a blanket benefit bar. Eating is a benefit.
-/
namespace Talmud.EatingBenefitSeparation
open Catalog

def test (v : Person) (eating benefit : Prop) := v=«rabbi-shimon-b-yehudah» ∧ (eating → benefit) ∧ ¬eating

theorem criterion (e b : Prop) (h : e → b) :
    test «rabbi-shimon-b-yehudah» e b ∧ ¬(¬b) ↔ b ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (e b x y : Prop) (h : e → b) (k : x → y) :
    test «rabbi-shimon-b-yehudah» (e ∨ x) (b ∨ y) ↔ test «rabbi-shimon-b-yehudah» e b ∧ test «rabbi-shimon-b-yehudah» x y := by
  simp [test] at * <;> grind

end Talmud.EatingBenefitSeparation
