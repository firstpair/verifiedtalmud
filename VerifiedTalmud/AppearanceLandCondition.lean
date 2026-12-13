import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 3:7:5. Rabbi Yehoshua ben Levi’s exemption for the landless is derived from the promise about land.
MODEL: Count two disjoint holdings in common units. Take possession as necessary only. Positive amounts do not by themselves impose an obligation.
-/
namespace Talmud.AppearanceLandCondition
open Catalog

def test (v : Person) (o : Prop) (a b : Nat) := v=«rabbi-yehoshua-b-levi» ∧ (a+b=0 → ¬o)

theorem criterion (o : Prop) (a b : Nat) (h : test «rabbi-yehoshua-b-levi» o a b) (p : o) :
    0<a ∨ 0<b := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) :
    (test «rabbi-yehoshua-b-levi» True a b ∧ test «rabbi-yehoshua-b-levi» False a b) ↔ 0<a+b := by
  simp [test] at * <;> grind

end Talmud.AppearanceLandCondition
