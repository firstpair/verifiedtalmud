import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 32b:4. Ḥiyya bar Abba participates in a dispute over whether interpretation reaches one preceding clause or two. Speaker assignments are not fixed.
MODEL: Compare only textual reach by positive backward distance, leaving the attributed consequences outside the model.
-/
namespace Talmud.VerseReachAlternatives
open Catalog

def test (v : Person) (extended : Prop) (distance : Nat) := v=«rabbi-chiyya-b-abba» ∧ 0<distance ∧ (distance≤1 ∨ extended ∧ distance≤2)

theorem criterion (d : Nat) :
    test «rabbi-chiyya-b-abba» True d ∧ ¬test «rabbi-chiyya-b-abba» False d ↔ d=2 := by
  simp [test] at * <;> grind

theorem boundary (d : Nat) :
    test «rabbi-chiyya-b-abba» True d ∧ test «rabbi-chiyya-b-abba» True (d+1) ↔ test «rabbi-chiyya-b-abba» False d := by
  simp [test] at * <;> grind

end Talmud.VerseReachAlternatives
