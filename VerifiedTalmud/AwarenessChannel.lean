import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 69a:5-6. Rabbi Yoḥanan and Reish Lakish differ over what must be forgotten to allow the full count in one lapse.
MODEL: Assume ignorance of karet. Awareness of Shabbat is supplied either by a labor prohibition or independently by limits under Rabbi Akiva.
-/
namespace Talmud.AwarenessChannel
open Catalog

def test (v : Person) (ban limits : Prop) := (ban ∨ limits) ∧ (v=«rabbi-yochanan-b-napacha» ∨ ¬ban)

theorem necessary (b l : Prop) :
    test «rabbi-shimon-b-lakish» b l ↔ l ∧ ¬b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem separate (b l : Prop) :
    test «rabbi-yochanan-b-napacha» b l ∧ ¬test «rabbi-shimon-b-lakish» b l ↔ b := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.AwarenessChannel
