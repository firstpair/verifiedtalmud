import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 1:3:6. Yoḥanan and Resh Lakish disagree on dedication of inferior regional produce within the seven kinds. Other species are excluded.
MODEL: Test post facto sanctification only. Ordinary produce within the seven kinds is assumed eligible.
-/
namespace Talmud.InferiorFirstFruitStatus
open Catalog

def test (v : Person) (seven inferior : Prop) := seven ∧ (v=«rabbi-shimon-b-lakish» ∨ v=«rabbi-yochanan-b-napacha» ∧ ¬inferior)

theorem criterion (s i : Prop) :
    test «rabbi-shimon-b-lakish» s i ∧ ¬test «rabbi-yochanan-b-napacha» s i ↔ s ∧ i := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (s i : Prop) :
    ¬test «rabbi-yochanan-b-napacha» s i ∧ ¬test «rabbi-shimon-b-lakish» s i ↔ ¬s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.InferiorFirstFruitStatus
