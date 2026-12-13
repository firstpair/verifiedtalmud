import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 29b:3-6. Reish Lakish locates the act at completion. Rabbi Yoḥanan includes its earlier stage.
MODEL: Test only the reported outside-then-inside distinction in a two-stage chronology, excluding the agreed invalid cases.
-/
namespace Talmud.CompletionDispute
open Catalog

def test (v : Person) (early late : Prop) := late ∨ (v=«rabbi-yochanan-b-napacha» ∧ early)

theorem gap (e l : Prop) :
    (test «rabbi-yochanan-b-napacha» e l ∧ ¬test «rabbi-shimon-b-lakish» e l) ↔ e ∧ ¬l := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem swap (e l : Prop) :
    (test «rabbi-yochanan-b-napacha» e l ↔ test «rabbi-yochanan-b-napacha» l e) ∧ (¬(test «rabbi-shimon-b-lakish» e l ↔ test «rabbi-shimon-b-lakish» l e) ↔ ¬(e ↔ l)) := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.CompletionDispute
