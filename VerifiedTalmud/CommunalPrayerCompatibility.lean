import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 8a:12-13. The reply limits Rabbi Ami’s sincerity requirement to individuals and Shmuel’s counterexample to communal prayer.
MODEL: Test compatibility with a necessary condition only. A communal exception leaves an answer possible, not guaranteed.
-/
namespace Talmud.CommunalPrayerCompatibility
open Catalog

def test (v w : Person) (c s h : Prop) := v=«rabbi-ammi» ∧ w=«shmuel-(amora)» ∧ ((h ∧ ¬c → s))

theorem criterion (s h : Prop) :
    test «rabbi-ammi» «shmuel-(amora)» True s h ∧ ¬test «rabbi-ammi» «shmuel-(amora)» False s h ↔ h ∧ ¬s := by
  simp [test,«rabbi-ammi»,«shmuel-(amora)»] at * <;> grind

theorem boundary (c s : Prop) :
    test «rabbi-ammi» «shmuel-(amora)» c s True ∧ test «rabbi-ammi» «shmuel-(amora)» c s False ↔ c ∨ s := by
  simp [test,«rabbi-ammi»,«shmuel-(amora)»] at * <;> grind

end Talmud.CommunalPrayerCompatibility
