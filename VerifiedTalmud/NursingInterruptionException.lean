import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 60a:4. Rabbi Yehoshua distinguishes continuation from resumption after twenty-four months, unlike Rabbi Eliezer’s limit.
MODEL: Limit to the stated five-year horizon. The interruption flag means a qualifying cessation after the limit.
-/
namespace Talmud.NursingInterruptionException
open Catalog

def test (v : Person) (i : Prop) (m : Nat) := m≤60 ∧ (v=«rabbi-eliezer-b-hyrcanus» ∧ m≤24 ∨ v=«rabbi-yehoshua-b-hananyah» ∧ (m≤24 ∨ ¬i))

theorem criterion (i : Prop) (m : Nat) :
    test «rabbi-yehoshua-b-hananyah» i m ∧ ¬test «rabbi-eliezer-b-hyrcanus» i m ↔ 24<m ∧ m≤60 ∧ ¬i := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (m : Nat) (h : 24<m) (q : m≤60) :
    test «rabbi-yehoshua-b-hananyah» False m ∧ ¬test «rabbi-yehoshua-b-hananyah» True m ∧ ¬test «rabbi-eliezer-b-hyrcanus» False m := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.NursingInterruptionException
