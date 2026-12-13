import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 11a:11-12. Within days of niddah, Reish Lakish denies establishment and Rabbi Yoḥanan’s proposed defense distinguishes a closed origin.
MODEL: Compare possibility alone, holding all further establishment requirements in a single flag.
-/
namespace Talmud.ClosedOrigin
open Catalog

def test (v : Person) (closed other : Prop) := v=«rabbi-yochanan-b-napacha» ∧ closed ∧ other

theorem separation (c o : Prop) :
    (test «rabbi-yochanan-b-napacha» c o ∧ ¬test «rabbi-shimon-b-lakish» c o) ↔ c ∧ o := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem failure (c o : Prop) (h : ¬test «rabbi-yochanan-b-napacha» c o) (k : o) :
    ¬c ∧ ¬test «rabbi-shimon-b-lakish» c o := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.ClosedOrigin
