import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 15a:3-5. Rabbi Eliezer requires protection while Rabbi Yehoshua permits exposure of doubtful teruma. The rejoinder distinguishes direct action.
MODEL: Test secure placement and covering as separate protections. Exclude direct impurity under both cited precedents.
-/
namespace Talmud.BarrelExposureDistinction
open Catalog

def test (v : Person) (s c d : Prop) := ¬d ∧ (v=«rabbi-eliezer-b-hyrcanus» ∧ s ∧ c ∨ v=«rabbi-yehoshua-b-hananyah»)

theorem criterion (s c d : Prop) :
    test «rabbi-yehoshua-b-hananyah» s c d ∧ ¬test «rabbi-eliezer-b-hyrcanus» s c d ↔ ¬d ∧ (¬s ∨ ¬c) := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (s c d : Prop) :
    ¬test «rabbi-eliezer-b-hyrcanus» s c d ∧ ¬test «rabbi-yehoshua-b-hananyah» s c d ↔ d := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.BarrelExposureDistinction
