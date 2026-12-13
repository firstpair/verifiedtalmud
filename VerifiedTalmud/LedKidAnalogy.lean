import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 1:11:2. Rabbi Yudan narrows the House of Shammai’s apparent objection to carrying the kid and compares leading it to watering it.
MODEL: For the same live animal distinguish carrying c and leading on foot. Treat permission to lead for water w as the analogy’s premise. Limit the conclusion to this objection against delivery d.
-/
namespace Talmud.LedKidAnalogy
open Catalog

def test (v : Person) (c w d : Prop) := v=«rabbi-yudan» ∧ ((c → ¬d) ∧ (¬c → (d ↔ w)))

theorem criterion (c w : Prop) :
    test «rabbi-yudan» c w True ↔ ¬c ∧ w := by
  simp [test] at * <;> grind

theorem boundary (c d : Prop) :
    test «rabbi-yudan» c True d ∧ test «rabbi-yudan» c False d ↔ c ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.LedKidAnalogy
